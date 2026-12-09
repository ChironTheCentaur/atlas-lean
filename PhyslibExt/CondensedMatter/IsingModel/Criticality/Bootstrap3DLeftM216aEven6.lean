/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216aCore

/-!
# Mixed Even Continuum Chunk 6 for `[0.5045, 0.5060] x [1.1650, 1.17125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `lm216a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm216a_ev12_0 :
    lm216a_evBoxOk 12 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_1 :
    lm216a_evBoxOk 12 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_2 :
    lm216a_evBoxOk 12 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_3 :
    lm216a_evBoxOk 12 ⟨55, 56, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_4 :
    lm216a_evBoxOk 12 ⟨56, 57, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_5 :
    lm216a_evBoxOk 12 ⟨57, 58, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_6 :
    lm216a_evBoxOk 12 ⟨58, 59, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_7 :
    lm216a_evBoxOk 12 ⟨59, 60, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_8 :
    lm216a_evBoxOk 12 ⟨60, 61, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_9 :
    lm216a_evBoxOk 12 ⟨122, 123, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_10 :
    lm216a_evBoxOk 12 ⟨123, 124, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_11 :
    lm216a_evBoxOk 12 ⟨124, 125, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_12 :
    lm216a_evBoxOk 12 ⟨125, 126, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_13 :
    lm216a_evBoxOk 12 ⟨63, 64, 4, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_14 :
    lm216a_evBoxOk 12 ⟨64, 65, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_15 :
    lm216a_evBoxOk 12 ⟨65, 66, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_16 :
    lm216a_evBoxOk 12 ⟨66, 67, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_17 :
    lm216a_evBoxOk 12 ⟨67, 68, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_18 :
    lm216a_evBoxOk 12 ⟨68, 69, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_19 :
    lm216a_evBoxOk 12 ⟨69, 70, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_20 :
    lm216a_evBoxOk 12 ⟨70, 71, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_21 :
    lm216a_evBoxOk 12 ⟨71, 72, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_22 :
    lm216a_evBoxOk 12 ⟨36, 37, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_23 :
    lm216a_evBoxOk 12 ⟨37, 38, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_24 :
    lm216a_evBoxOk 12 ⟨38, 39, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_25 :
    lm216a_evBoxOk 12 ⟨39, 40, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_26 :
    lm216a_evBoxOk 12 ⟨40, 41, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_27 :
    lm216a_evBoxOk 12 ⟨41, 42, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_28 :
    lm216a_evBoxOk 12 ⟨42, 43, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_29 :
    lm216a_evBoxOk 12 ⟨43, 44, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_30 :
    lm216a_evBoxOk 12 ⟨44, 45, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_31 :
    lm216a_evBoxOk 12 ⟨45, 46, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_32 :
    lm216a_evBoxOk 12 ⟨46, 47, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_33 :
    lm216a_evBoxOk 12 ⟨47, 48, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_34 :
    lm216a_evBoxOk 12 ⟨24, 25, 1, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_35 :
    lm216a_evBoxOk 12 ⟨25, 26, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_36 :
    lm216a_evBoxOk 12 ⟨26, 27, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_37 :
    lm216a_evBoxOk 12 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_38 :
    lm216a_evBoxOk 12 ⟨28, 29, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_39 :
    lm216a_evBoxOk 12 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_40 :
    lm216a_evBoxOk 12 ⟨30, 31, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_41 :
    lm216a_evBoxOk 12 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_42 :
    lm216a_evBoxOk 12 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_43 :
    lm216a_evBoxOk 12 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_44 :
    lm216a_evBoxOk 12 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_45 :
    lm216a_evBoxOk 12 ⟨35, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_46 :
    lm216a_evBoxOk 12 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_47 :
    lm216a_evBoxOk 12 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_48 :
    lm216a_evBoxOk 12 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev12_49 :
    lm216a_evBoxOk 12 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm216a_ev12_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_m11 lm216a_m12 lm216a_m22
      lm216a_m11Col lm216a_m12Col lm216a_m22Col
      lm216a_hsI lm216a_hσI lm216a_heI
      12 40 1 13 1 lm216a_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev12_49 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
