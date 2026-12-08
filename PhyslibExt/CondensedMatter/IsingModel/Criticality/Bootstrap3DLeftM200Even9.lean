/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM200Core

/-!
# Mixed Even Continuum Chunk 9 for `[0.5030, 0.5045] x [1.0900, 1.1025]` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..18]` for `lm200` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm200_ev18_0 :
    lm200_evBoxOk 18 ⟨38, 39, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_1 :
    lm200_evBoxOk 18 ⟨39, 40, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_2 :
    lm200_evBoxOk 18 ⟨40, 41, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_3 :
    lm200_evBoxOk 18 ⟨41, 42, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_4 :
    lm200_evBoxOk 18 ⟨42, 43, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_5 :
    lm200_evBoxOk 18 ⟨43, 44, 2, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_6 :
    lm200_evBoxOk 18 ⟨88, 89, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_7 :
    lm200_evBoxOk 18 ⟨89, 90, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_8 :
    lm200_evBoxOk 18 ⟨90, 91, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_9 :
    lm200_evBoxOk 18 ⟨91, 92, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_10 :
    lm200_evBoxOk 18 ⟨92, 93, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_11 :
    lm200_evBoxOk 18 ⟨93, 95, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_12 :
    lm200_evBoxOk 18 ⟨95, 97, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_13 :
    lm200_evBoxOk 18 ⟨97, 99, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_14 :
    lm200_evBoxOk 18 ⟨99, 101, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_15 :
    lm200_evBoxOk 18 ⟨101, 103, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_16 :
    lm200_evBoxOk 18 ⟨103, 105, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_17 :
    lm200_evBoxOk 18 ⟨105, 107, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_18 :
    lm200_evBoxOk 18 ⟨107, 109, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_19 :
    lm200_evBoxOk 18 ⟨109, 113, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_20 :
    lm200_evBoxOk 18 ⟨113, 117, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_21 :
    lm200_evBoxOk 18 ⟨117, 121, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_22 :
    lm200_evBoxOk 18 ⟨121, 125, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_23 :
    lm200_evBoxOk 18 ⟨125, 129, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev18_24 :
    lm200_evBoxOk 18 ⟨129, 133, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev18_25 :
    lm200_evBoxOk 18 ⟨133, 137, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev18_26 :
    lm200_evBoxOk 18 ⟨137, 141, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev18_27 :
    lm200_evBoxOk 18 ⟨141, 145, 4, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev18_28 :
    lm200_evBoxOk 18 ⟨145, 149, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev18_29 :
    lm200_evBoxOk 18 ⟨149, 153, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev18_30 :
    lm200_evBoxOk 18 ⟨153, 160, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm200_ev18_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_m11 lm200_m12 lm200_m22
      lm200_m11Col lm200_m12Col lm200_m22Col
      lm200_hsI lm200_hσI lm200_heI
      18 40 1 19 1 lm200_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev18_30 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
