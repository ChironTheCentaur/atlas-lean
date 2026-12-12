/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Core

/-!
# Mixed Even Continuum Chunk 6 for `[0.501828125, 0.501875] x [1.0905, 1.1055]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `lm1CapSl0` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl0_ev12_0 :
    lm1CapSl0_evBoxOk 12 ⟨26, 27, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_1 :
    lm1CapSl0_evBoxOk 12 ⟨27, 28, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_2 :
    lm1CapSl0_evBoxOk 12 ⟨28, 29, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_3 :
    lm1CapSl0_evBoxOk 12 ⟨29, 30, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_4 :
    lm1CapSl0_evBoxOk 12 ⟨60, 61, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_5 :
    lm1CapSl0_evBoxOk 12 ⟨61, 62, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_6 :
    lm1CapSl0_evBoxOk 12 ⟨62, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_7 :
    lm1CapSl0_evBoxOk 12 ⟨63, 64, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_8 :
    lm1CapSl0_evBoxOk 12 ⟨64, 65, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_9 :
    lm1CapSl0_evBoxOk 12 ⟨65, 66, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_10 :
    lm1CapSl0_evBoxOk 12 ⟨66, 67, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_11 :
    lm1CapSl0_evBoxOk 12 ⟨67, 68, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_12 :
    lm1CapSl0_evBoxOk 12 ⟨68, 69, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_13 :
    lm1CapSl0_evBoxOk 12 ⟨69, 70, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_14 :
    lm1CapSl0_evBoxOk 12 ⟨70, 71, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_15 :
    lm1CapSl0_evBoxOk 12 ⟨71, 72, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_16 :
    lm1CapSl0_evBoxOk 12 ⟨36, 37, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_17 :
    lm1CapSl0_evBoxOk 12 ⟨37, 38, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_18 :
    lm1CapSl0_evBoxOk 12 ⟨38, 39, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_19 :
    lm1CapSl0_evBoxOk 12 ⟨39, 40, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_20 :
    lm1CapSl0_evBoxOk 12 ⟨40, 41, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_21 :
    lm1CapSl0_evBoxOk 12 ⟨41, 42, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_22 :
    lm1CapSl0_evBoxOk 12 ⟨42, 43, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_23 :
    lm1CapSl0_evBoxOk 12 ⟨43, 44, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_24 :
    lm1CapSl0_evBoxOk 12 ⟨44, 45, 2, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_25 :
    lm1CapSl0_evBoxOk 12 ⟨45, 46, 2, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_26 :
    lm1CapSl0_evBoxOk 12 ⟨23, 24, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_27 :
    lm1CapSl0_evBoxOk 12 ⟨24, 25, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_28 :
    lm1CapSl0_evBoxOk 12 ⟨25, 26, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_29 :
    lm1CapSl0_evBoxOk 12 ⟨26, 27, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_30 :
    lm1CapSl0_evBoxOk 12 ⟨27, 28, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_31 :
    lm1CapSl0_evBoxOk 12 ⟨28, 29, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_32 :
    lm1CapSl0_evBoxOk 12 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_33 :
    lm1CapSl0_evBoxOk 12 ⟨30, 31, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_34 :
    lm1CapSl0_evBoxOk 12 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_35 :
    lm1CapSl0_evBoxOk 12 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_36 :
    lm1CapSl0_evBoxOk 12 ⟨33, 34, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_37 :
    lm1CapSl0_evBoxOk 12 ⟨34, 35, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_38 :
    lm1CapSl0_evBoxOk 12 ⟨35, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_39 :
    lm1CapSl0_evBoxOk 12 ⟨36, 38, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev12_40 :
    lm1CapSl0_evBoxOk 12 ⟨38, 40, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm1CapSl0_ev12_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_m11 lm1CapSl0_m12 lm1CapSl0_m22
      lm1CapSl0_m11Col lm1CapSl0_m12Col lm1CapSl0_m22Col
      lm1CapSl0_hsI lm1CapSl0_hσI lm1CapSl0_heI
      12 40 1 13 1 lm1CapSl0_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev12_40 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
