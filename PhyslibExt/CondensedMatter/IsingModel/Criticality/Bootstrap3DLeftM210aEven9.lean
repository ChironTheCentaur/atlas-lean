/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210aCore

/-!
# Mixed Even Continuum Chunk 9 for `[0.5045, 0.5060] x [1.0900, 1.09625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..20]` for `lm210a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm210a_ev18_0 :
    lm210a_evBoxOk 18 ⟨38, 39, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_1 :
    lm210a_evBoxOk 18 ⟨39, 40, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_2 :
    lm210a_evBoxOk 18 ⟨40, 41, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_3 :
    lm210a_evBoxOk 18 ⟨41, 42, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_4 :
    lm210a_evBoxOk 18 ⟨42, 43, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_5 :
    lm210a_evBoxOk 18 ⟨43, 44, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_6 :
    lm210a_evBoxOk 18 ⟨88, 89, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_7 :
    lm210a_evBoxOk 18 ⟨89, 90, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_8 :
    lm210a_evBoxOk 18 ⟨90, 91, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_9 :
    lm210a_evBoxOk 18 ⟨91, 92, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_10 :
    lm210a_evBoxOk 18 ⟨92, 93, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_11 :
    lm210a_evBoxOk 18 ⟨93, 95, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_12 :
    lm210a_evBoxOk 18 ⟨95, 97, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_13 :
    lm210a_evBoxOk 18 ⟨97, 99, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_14 :
    lm210a_evBoxOk 18 ⟨99, 101, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_15 :
    lm210a_evBoxOk 18 ⟨101, 103, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_16 :
    lm210a_evBoxOk 18 ⟨103, 105, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_17 :
    lm210a_evBoxOk 18 ⟨105, 107, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_18 :
    lm210a_evBoxOk 18 ⟨107, 109, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_19 :
    lm210a_evBoxOk 18 ⟨109, 113, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_20 :
    lm210a_evBoxOk 18 ⟨113, 117, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_21 :
    lm210a_evBoxOk 18 ⟨117, 121, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_22 :
    lm210a_evBoxOk 18 ⟨121, 125, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_23 :
    lm210a_evBoxOk 18 ⟨125, 129, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_24 :
    lm210a_evBoxOk 18 ⟨129, 133, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_25 :
    lm210a_evBoxOk 18 ⟨133, 137, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_26 :
    lm210a_evBoxOk 18 ⟨137, 141, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_27 :
    lm210a_evBoxOk 18 ⟨141, 145, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_28 :
    lm210a_evBoxOk 18 ⟨145, 149, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_29 :
    lm210a_evBoxOk 18 ⟨149, 153, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev18_30 :
    lm210a_evBoxOk 18 ⟨153, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm210a_ev18_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      18 40 1 19 1 lm210a_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev18_30 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm210a_ev20_0 :
    lm210a_evBoxOk 20 ⟨42, 43, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_1 :
    lm210a_evBoxOk 20 ⟨43, 44, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_2 :
    lm210a_evBoxOk 20 ⟨44, 45, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_3 :
    lm210a_evBoxOk 20 ⟨45, 46, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_4 :
    lm210a_evBoxOk 20 ⟨46, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_5 :
    lm210a_evBoxOk 20 ⟨47, 48, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_6 :
    lm210a_evBoxOk 20 ⟨48, 49, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_7 :
    lm210a_evBoxOk 20 ⟨49, 50, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_8 :
    lm210a_evBoxOk 20 ⟨50, 51, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_9 :
    lm210a_evBoxOk 20 ⟨51, 52, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_10 :
    lm210a_evBoxOk 20 ⟨52, 53, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_11 :
    lm210a_evBoxOk 20 ⟨53, 54, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_12 :
    lm210a_evBoxOk 20 ⟨54, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_13 :
    lm210a_evBoxOk 20 ⟨55, 56, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_14 :
    lm210a_evBoxOk 20 ⟨56, 57, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_15 :
    lm210a_evBoxOk 20 ⟨57, 58, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_16 :
    lm210a_evBoxOk 20 ⟨29, 30, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_17 :
    lm210a_evBoxOk 20 ⟨30, 31, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_18 :
    lm210a_evBoxOk 20 ⟨31, 32, 1, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_19 :
    lm210a_evBoxOk 20 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_20 :
    lm210a_evBoxOk 20 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_21 :
    lm210a_evBoxOk 20 ⟨34, 35, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_22 :
    lm210a_evBoxOk 20 ⟨35, 36, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_23 :
    lm210a_evBoxOk 20 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_24 :
    lm210a_evBoxOk 20 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_25 :
    lm210a_evBoxOk 20 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev20_26 :
    lm210a_evBoxOk 20 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm210a_ev20_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      20 40 1 21 1 lm210a_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev20_26 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
