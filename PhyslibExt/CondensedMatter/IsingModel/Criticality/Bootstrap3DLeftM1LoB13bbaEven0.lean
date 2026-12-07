/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB13bbaCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5045, 0.5060] x [0.8750, 0.8875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..2]` for `lm1LoB13bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1LoB13bba_ev0_0 :
    lm1LoB13bba_evBoxOk 0 ⟨48, 49, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_1 :
    lm1LoB13bba_evBoxOk 0 ⟨49, 51, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_2 :
    lm1LoB13bba_evBoxOk 0 ⟨51, 53, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_3 :
    lm1LoB13bba_evBoxOk 0 ⟨53, 57, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_4 :
    lm1LoB13bba_evBoxOk 0 ⟨57, 61, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_5 :
    lm1LoB13bba_evBoxOk 0 ⟨61, 65, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_6 :
    lm1LoB13bba_evBoxOk 0 ⟨65, 69, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_7 :
    lm1LoB13bba_evBoxOk 0 ⟨69, 73, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_8 :
    lm1LoB13bba_evBoxOk 0 ⟨73, 77, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_9 :
    lm1LoB13bba_evBoxOk 0 ⟨77, 81, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_10 :
    lm1LoB13bba_evBoxOk 0 ⟨81, 85, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_11 :
    lm1LoB13bba_evBoxOk 0 ⟨85, 89, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_12 :
    lm1LoB13bba_evBoxOk 0 ⟨89, 93, 16, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_13 :
    lm1LoB13bba_evBoxOk 0 ⟨93, 97, 16, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_14 :
    lm1LoB13bba_evBoxOk 0 ⟨97, 105, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_15 :
    lm1LoB13bba_evBoxOk 0 ⟨105, 113, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_16 :
    lm1LoB13bba_evBoxOk 0 ⟨113, 121, 16, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_17 :
    lm1LoB13bba_evBoxOk 0 ⟨121, 129, 16, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_18 :
    lm1LoB13bba_evBoxOk 0 ⟨129, 137, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_19 :
    lm1LoB13bba_evBoxOk 0 ⟨137, 145, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_20 :
    lm1LoB13bba_evBoxOk 0 ⟨145, 161, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_21 :
    lm1LoB13bba_evBoxOk 0 ⟨161, 177, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_22 :
    lm1LoB13bba_evBoxOk 0 ⟨177, 193, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_23 :
    lm1LoB13bba_evBoxOk 0 ⟨193, 209, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_24 :
    lm1LoB13bba_evBoxOk 0 ⟨209, 225, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_25 :
    lm1LoB13bba_evBoxOk 0 ⟨225, 241, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_26 :
    lm1LoB13bba_evBoxOk 0 ⟨241, 273, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_27 :
    lm1LoB13bba_evBoxOk 0 ⟨546, 593, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev0_28 :
    lm1LoB13bba_evBoxOk 0 ⟨593, 640, 32, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB13bba_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bba_m11 lm1LoB13bba_m12 lm1LoB13bba_m22
      lm1LoB13bba_m11Col lm1LoB13bba_m12Col lm1LoB13bba_m22Col
      lm1LoB13bba_hsI lm1LoB13bba_hσI lm1LoB13bba_heI
      0 20 1 3 1 lm1LoB13bba_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev0_28 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm1LoB13bba_ev2_0 :
    lm1LoB13bba_evBoxOk 2 ⟨48, 49, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_1 :
    lm1LoB13bba_evBoxOk 2 ⟨49, 51, 16, 9, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_2 :
    lm1LoB13bba_evBoxOk 2 ⟨51, 53, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_3 :
    lm1LoB13bba_evBoxOk 2 ⟨53, 55, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_4 :
    lm1LoB13bba_evBoxOk 2 ⟨55, 57, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_5 :
    lm1LoB13bba_evBoxOk 2 ⟨57, 59, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_6 :
    lm1LoB13bba_evBoxOk 2 ⟨59, 63, 16, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_7 :
    lm1LoB13bba_evBoxOk 2 ⟨63, 67, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_8 :
    lm1LoB13bba_evBoxOk 2 ⟨67, 71, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_9 :
    lm1LoB13bba_evBoxOk 2 ⟨71, 73, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_10 :
    lm1LoB13bba_evBoxOk 2 ⟨73, 75, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_11 :
    lm1LoB13bba_evBoxOk 2 ⟨75, 77, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_12 :
    lm1LoB13bba_evBoxOk 2 ⟨77, 79, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_13 :
    lm1LoB13bba_evBoxOk 2 ⟨79, 81, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_14 :
    lm1LoB13bba_evBoxOk 2 ⟨81, 83, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_15 :
    lm1LoB13bba_evBoxOk 2 ⟨83, 85, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_16 :
    lm1LoB13bba_evBoxOk 2 ⟨85, 87, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_17 :
    lm1LoB13bba_evBoxOk 2 ⟨87, 89, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_18 :
    lm1LoB13bba_evBoxOk 2 ⟨89, 91, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_19 :
    lm1LoB13bba_evBoxOk 2 ⟨91, 93, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_20 :
    lm1LoB13bba_evBoxOk 2 ⟨93, 97, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_21 :
    lm1LoB13bba_evBoxOk 2 ⟨97, 101, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_22 :
    lm1LoB13bba_evBoxOk 2 ⟨101, 105, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_23 :
    lm1LoB13bba_evBoxOk 2 ⟨105, 109, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_24 :
    lm1LoB13bba_evBoxOk 2 ⟨109, 117, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_25 :
    lm1LoB13bba_evBoxOk 2 ⟨117, 125, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_26 :
    lm1LoB13bba_evBoxOk 2 ⟨125, 133, 16, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_27 :
    lm1LoB13bba_evBoxOk 2 ⟨133, 141, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_28 :
    lm1LoB13bba_evBoxOk 2 ⟨141, 149, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_29 :
    lm1LoB13bba_evBoxOk 2 ⟨149, 165, 16, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_30 :
    lm1LoB13bba_evBoxOk 2 ⟨165, 181, 16, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_31 :
    lm1LoB13bba_evBoxOk 2 ⟨181, 197, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_32 :
    lm1LoB13bba_evBoxOk 2 ⟨197, 213, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_33 :
    lm1LoB13bba_evBoxOk 2 ⟨213, 229, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_34 :
    lm1LoB13bba_evBoxOk 2 ⟨229, 245, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_35 :
    lm1LoB13bba_evBoxOk 2 ⟨245, 277, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_36 :
    lm1LoB13bba_evBoxOk 2 ⟨554, 597, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bba_ev2_37 :
    lm1LoB13bba_evBoxOk 2 ⟨597, 640, 32, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB13bba_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bba_m11 lm1LoB13bba_m12 lm1LoB13bba_m22
      lm1LoB13bba_m11Col lm1LoB13bba_m12Col lm1LoB13bba_m22Col
      lm1LoB13bba_hsI lm1LoB13bba_hσI lm1LoB13bba_heI
      2 20 1 3 1 lm1LoB13bba_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bba_ev2_37 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
