/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Core

/-!
# Mixed Even Chunk 10 for `[0.51425,0.5145]x[1.368,1.3695]` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..20]` for `hr1l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr1l_00_ev20_0 :
    hr1l_00_evBoxOk 20 ⟨84, 85, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_1 :
    hr1l_00_evBoxOk 20 ⟨85, 86, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_2 :
    hr1l_00_evBoxOk 20 ⟨86, 87, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_3 :
    hr1l_00_evBoxOk 20 ⟨87, 89, 4, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_4 :
    hr1l_00_evBoxOk 20 ⟨89, 91, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_5 :
    hr1l_00_evBoxOk 20 ⟨91, 93, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_6 :
    hr1l_00_evBoxOk 20 ⟨93, 95, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_7 :
    hr1l_00_evBoxOk 20 ⟨95, 97, 4, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_8 :
    hr1l_00_evBoxOk 20 ⟨97, 99, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_9 :
    hr1l_00_evBoxOk 20 ⟨99, 101, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_10 :
    hr1l_00_evBoxOk 20 ⟨101, 103, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_11 :
    hr1l_00_evBoxOk 20 ⟨103, 105, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_12 :
    hr1l_00_evBoxOk 20 ⟨105, 107, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_13 :
    hr1l_00_evBoxOk 20 ⟨107, 109, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_14 :
    hr1l_00_evBoxOk 20 ⟨109, 111, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_15 :
    hr1l_00_evBoxOk 20 ⟨111, 113, 4, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_16 :
    hr1l_00_evBoxOk 20 ⟨113, 115, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_17 :
    hr1l_00_evBoxOk 20 ⟨115, 117, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_18 :
    hr1l_00_evBoxOk 20 ⟨117, 119, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_19 :
    hr1l_00_evBoxOk 20 ⟨119, 121, 4, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_20 :
    hr1l_00_evBoxOk 20 ⟨121, 123, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_21 :
    hr1l_00_evBoxOk 20 ⟨123, 125, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_22 :
    hr1l_00_evBoxOk 20 ⟨125, 127, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_23 :
    hr1l_00_evBoxOk 20 ⟨127, 129, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_24 :
    hr1l_00_evBoxOk 20 ⟨129, 131, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_25 :
    hr1l_00_evBoxOk 20 ⟨131, 133, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_26 :
    hr1l_00_evBoxOk 20 ⟨133, 135, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_27 :
    hr1l_00_evBoxOk 20 ⟨135, 137, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_28 :
    hr1l_00_evBoxOk 20 ⟨137, 139, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_29 :
    hr1l_00_evBoxOk 20 ⟨139, 141, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_30 :
    hr1l_00_evBoxOk 20 ⟨141, 143, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_31 :
    hr1l_00_evBoxOk 20 ⟨143, 145, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_32 :
    hr1l_00_evBoxOk 20 ⟨145, 147, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_33 :
    hr1l_00_evBoxOk 20 ⟨147, 149, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_34 :
    hr1l_00_evBoxOk 20 ⟨149, 151, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_35 :
    hr1l_00_evBoxOk 20 ⟨151, 153, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_36 :
    hr1l_00_evBoxOk 20 ⟨153, 155, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_37 :
    hr1l_00_evBoxOk 20 ⟨155, 157, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_38 :
    hr1l_00_evBoxOk 20 ⟨157, 159, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_39 :
    hr1l_00_evBoxOk 20 ⟨159, 163, 4, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_40 :
    hr1l_00_evBoxOk 20 ⟨163, 167, 4, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_41 :
    hr1l_00_evBoxOk 20 ⟨167, 171, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_42 :
    hr1l_00_evBoxOk 20 ⟨171, 175, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_43 :
    hr1l_00_evBoxOk 20 ⟨175, 179, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_44 :
    hr1l_00_evBoxOk 20 ⟨179, 183, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_45 :
    hr1l_00_evBoxOk 20 ⟨183, 187, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr1l_00_ev20_46 :
    hr1l_00_evBoxOk 20 ⟨187, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem hr1l_00_ev20_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_m11 hr1l_00_m12 hr1l_00_m22
      hr1l_00_m11Col hr1l_00_m12Col hr1l_00_m22Col
      hr1l_00_hsI hr1l_00_hσI hr1l_00_heI
      20 48 1 21 1 hr1l_00_ev20_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr1l_00_ev20_46 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
