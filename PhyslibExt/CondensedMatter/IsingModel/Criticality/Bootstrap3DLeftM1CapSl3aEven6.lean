/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3aCore

/-!
# Mixed Even Continuum Chunk 6 for `[0.501828125, 0.501875] x [1.1355, 1.1450]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `lm1CapSl3a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl3a_ev12_0 :
    lm1CapSl3a_evBoxOk 12 ⟨26, 27, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_1 :
    lm1CapSl3a_evBoxOk 12 ⟨27, 28, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_2 :
    lm1CapSl3a_evBoxOk 12 ⟨28, 29, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_3 :
    lm1CapSl3a_evBoxOk 12 ⟨29, 30, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_4 :
    lm1CapSl3a_evBoxOk 12 ⟨60, 61, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_5 :
    lm1CapSl3a_evBoxOk 12 ⟨61, 62, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_6 :
    lm1CapSl3a_evBoxOk 12 ⟨62, 63, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_7 :
    lm1CapSl3a_evBoxOk 12 ⟨63, 64, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_8 :
    lm1CapSl3a_evBoxOk 12 ⟨64, 65, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_9 :
    lm1CapSl3a_evBoxOk 12 ⟨65, 66, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_10 :
    lm1CapSl3a_evBoxOk 12 ⟨66, 67, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_11 :
    lm1CapSl3a_evBoxOk 12 ⟨67, 68, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_12 :
    lm1CapSl3a_evBoxOk 12 ⟨68, 69, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_13 :
    lm1CapSl3a_evBoxOk 12 ⟨69, 70, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_14 :
    lm1CapSl3a_evBoxOk 12 ⟨70, 71, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_15 :
    lm1CapSl3a_evBoxOk 12 ⟨71, 72, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_16 :
    lm1CapSl3a_evBoxOk 12 ⟨72, 73, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_17 :
    lm1CapSl3a_evBoxOk 12 ⟨73, 75, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_18 :
    lm1CapSl3a_evBoxOk 12 ⟨75, 77, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_19 :
    lm1CapSl3a_evBoxOk 12 ⟨77, 79, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_20 :
    lm1CapSl3a_evBoxOk 12 ⟨79, 81, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_21 :
    lm1CapSl3a_evBoxOk 12 ⟨81, 83, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_22 :
    lm1CapSl3a_evBoxOk 12 ⟨83, 85, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_23 :
    lm1CapSl3a_evBoxOk 12 ⟨85, 87, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_24 :
    lm1CapSl3a_evBoxOk 12 ⟨87, 89, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_25 :
    lm1CapSl3a_evBoxOk 12 ⟨89, 91, 4, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_26 :
    lm1CapSl3a_evBoxOk 12 ⟨91, 93, 4, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_27 :
    lm1CapSl3a_evBoxOk 12 ⟨93, 97, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_28 :
    lm1CapSl3a_evBoxOk 12 ⟨97, 101, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_29 :
    lm1CapSl3a_evBoxOk 12 ⟨101, 105, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_30 :
    lm1CapSl3a_evBoxOk 12 ⟨105, 109, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_31 :
    lm1CapSl3a_evBoxOk 12 ⟨109, 113, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_32 :
    lm1CapSl3a_evBoxOk 12 ⟨113, 117, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_33 :
    lm1CapSl3a_evBoxOk 12 ⟨117, 121, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_34 :
    lm1CapSl3a_evBoxOk 12 ⟨121, 125, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_35 :
    lm1CapSl3a_evBoxOk 12 ⟨125, 129, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_36 :
    lm1CapSl3a_evBoxOk 12 ⟨129, 133, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_37 :
    lm1CapSl3a_evBoxOk 12 ⟨133, 137, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_38 :
    lm1CapSl3a_evBoxOk 12 ⟨137, 141, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_39 :
    lm1CapSl3a_evBoxOk 12 ⟨141, 145, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_40 :
    lm1CapSl3a_evBoxOk 12 ⟨145, 153, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_ev12_41 :
    lm1CapSl3a_evBoxOk 12 ⟨153, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1CapSl3a_ev12_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3a_m11 lm1CapSl3a_m12 lm1CapSl3a_m22
      lm1CapSl3a_m11Col lm1CapSl3a_m12Col lm1CapSl3a_m22Col
      lm1CapSl3a_hsI lm1CapSl3a_hσI lm1CapSl3a_heI
      12 40 1 13 1 lm1CapSl3a_ev12_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_ev12_41 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
