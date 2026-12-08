/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Core

/-!
# Mixed Even Continuum Chunk 7 for `[0.501828125, 0.501875] x [1.0905, 1.1055]` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..14]` for `lm1CapSl0` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl0_ev14_0 :
    lm1CapSl0_evBoxOk 14 ⟨30, 31, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_1 :
    lm1CapSl0_evBoxOk 14 ⟨31, 32, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_2 :
    lm1CapSl0_evBoxOk 14 ⟨32, 33, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_3 :
    lm1CapSl0_evBoxOk 14 ⟨33, 34, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_4 :
    lm1CapSl0_evBoxOk 14 ⟨34, 35, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_5 :
    lm1CapSl0_evBoxOk 14 ⟨35, 36, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_6 :
    lm1CapSl0_evBoxOk 14 ⟨36, 37, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_7 :
    lm1CapSl0_evBoxOk 14 ⟨74, 75, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_8 :
    lm1CapSl0_evBoxOk 14 ⟨75, 76, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_9 :
    lm1CapSl0_evBoxOk 14 ⟨76, 77, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_10 :
    lm1CapSl0_evBoxOk 14 ⟨77, 78, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_11 :
    lm1CapSl0_evBoxOk 14 ⟨39, 40, 2, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_12 :
    lm1CapSl0_evBoxOk 14 ⟨40, 41, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_13 :
    lm1CapSl0_evBoxOk 14 ⟨41, 42, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_14 :
    lm1CapSl0_evBoxOk 14 ⟨42, 43, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_15 :
    lm1CapSl0_evBoxOk 14 ⟨43, 44, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_16 :
    lm1CapSl0_evBoxOk 14 ⟨44, 45, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_17 :
    lm1CapSl0_evBoxOk 14 ⟨45, 46, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_18 :
    lm1CapSl0_evBoxOk 14 ⟨46, 47, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_19 :
    lm1CapSl0_evBoxOk 14 ⟨47, 48, 2, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_20 :
    lm1CapSl0_evBoxOk 14 ⟨48, 49, 2, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_21 :
    lm1CapSl0_evBoxOk 14 ⟨49, 51, 2, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_22 :
    lm1CapSl0_evBoxOk 14 ⟨51, 53, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_23 :
    lm1CapSl0_evBoxOk 14 ⟨53, 55, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_24 :
    lm1CapSl0_evBoxOk 14 ⟨55, 57, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_25 :
    lm1CapSl0_evBoxOk 14 ⟨57, 59, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_26 :
    lm1CapSl0_evBoxOk 14 ⟨59, 61, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_27 :
    lm1CapSl0_evBoxOk 14 ⟨61, 63, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_28 :
    lm1CapSl0_evBoxOk 14 ⟨63, 65, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_29 :
    lm1CapSl0_evBoxOk 14 ⟨65, 67, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_30 :
    lm1CapSl0_evBoxOk 14 ⟨67, 69, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_31 :
    lm1CapSl0_evBoxOk 14 ⟨69, 71, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_32 :
    lm1CapSl0_evBoxOk 14 ⟨71, 73, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_33 :
    lm1CapSl0_evBoxOk 14 ⟨73, 77, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_ev14_34 :
    lm1CapSl0_evBoxOk 14 ⟨77, 80, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1CapSl0_ev14_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_m11 lm1CapSl0_m12 lm1CapSl0_m22
      lm1CapSl0_m11Col lm1CapSl0_m12Col lm1CapSl0_m22Col
      lm1CapSl0_hsI lm1CapSl0_hσI lm1CapSl0_heI
      14 40 1 15 1 lm1CapSl0_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_ev14_34 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
