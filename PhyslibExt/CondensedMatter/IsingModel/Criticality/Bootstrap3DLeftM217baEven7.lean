/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217baCore

/-!
# Mixed Even Continuum Chunk 7 for `[0.5045, 0.5060] x [1.18375, 1.186875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..14]` for `lm217ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217ba_ev14_0 :
    lm217ba_evBoxOk 14 ⟨30, 31, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_1 :
    lm217ba_evBoxOk 14 ⟨31, 32, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_2 :
    lm217ba_evBoxOk 14 ⟨32, 33, 2, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_3 :
    lm217ba_evBoxOk 14 ⟨66, 67, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_4 :
    lm217ba_evBoxOk 14 ⟨67, 68, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_5 :
    lm217ba_evBoxOk 14 ⟨68, 69, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_6 :
    lm217ba_evBoxOk 14 ⟨69, 70, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_7 :
    lm217ba_evBoxOk 14 ⟨70, 71, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_8 :
    lm217ba_evBoxOk 14 ⟨71, 72, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_9 :
    lm217ba_evBoxOk 14 ⟨72, 73, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_10 :
    lm217ba_evBoxOk 14 ⟨73, 74, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_11 :
    lm217ba_evBoxOk 14 ⟨74, 75, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_12 :
    lm217ba_evBoxOk 14 ⟨75, 76, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_13 :
    lm217ba_evBoxOk 14 ⟨76, 77, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_14 :
    lm217ba_evBoxOk 14 ⟨77, 78, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_15 :
    lm217ba_evBoxOk 14 ⟨78, 79, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_16 :
    lm217ba_evBoxOk 14 ⟨79, 81, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_17 :
    lm217ba_evBoxOk 14 ⟨81, 83, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_18 :
    lm217ba_evBoxOk 14 ⟨83, 85, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_19 :
    lm217ba_evBoxOk 14 ⟨85, 87, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_20 :
    lm217ba_evBoxOk 14 ⟨87, 89, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_21 :
    lm217ba_evBoxOk 14 ⟨89, 91, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_22 :
    lm217ba_evBoxOk 14 ⟨91, 93, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_23 :
    lm217ba_evBoxOk 14 ⟨93, 95, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_24 :
    lm217ba_evBoxOk 14 ⟨95, 97, 4, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_25 :
    lm217ba_evBoxOk 14 ⟨97, 99, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_26 :
    lm217ba_evBoxOk 14 ⟨99, 103, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_27 :
    lm217ba_evBoxOk 14 ⟨103, 107, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_28 :
    lm217ba_evBoxOk 14 ⟨107, 111, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_29 :
    lm217ba_evBoxOk 14 ⟨111, 115, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_30 :
    lm217ba_evBoxOk 14 ⟨115, 119, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_31 :
    lm217ba_evBoxOk 14 ⟨119, 123, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_32 :
    lm217ba_evBoxOk 14 ⟨123, 127, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_33 :
    lm217ba_evBoxOk 14 ⟨127, 131, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_34 :
    lm217ba_evBoxOk 14 ⟨131, 135, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_35 :
    lm217ba_evBoxOk 14 ⟨135, 139, 4, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_36 :
    lm217ba_evBoxOk 14 ⟨139, 143, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_37 :
    lm217ba_evBoxOk 14 ⟨143, 147, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_38 :
    lm217ba_evBoxOk 14 ⟨147, 151, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_39 :
    lm217ba_evBoxOk 14 ⟨151, 155, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217ba_ev14_40 :
    lm217ba_evBoxOk 14 ⟨155, 160, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm217ba_ev14_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_m11 lm217ba_m12 lm217ba_m22
      lm217ba_m11Col lm217ba_m12Col lm217ba_m22Col
      lm217ba_hsI lm217ba_hσI lm217ba_heI
      14 40 1 15 1 lm217ba_ev14_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217ba_ev14_40 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
