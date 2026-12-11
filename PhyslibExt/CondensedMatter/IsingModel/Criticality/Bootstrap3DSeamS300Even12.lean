/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Even Chunk 12 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [24..24]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_ev24_0 :
    sms3_00_evBoxOk 24 ⟨100, 101, 4, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_1 :
    sms3_00_evBoxOk 24 ⟨101, 103, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_2 :
    sms3_00_evBoxOk 24 ⟨103, 105, 4, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_3 :
    sms3_00_evBoxOk 24 ⟨105, 107, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_4 :
    sms3_00_evBoxOk 24 ⟨107, 109, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_5 :
    sms3_00_evBoxOk 24 ⟨109, 111, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_6 :
    sms3_00_evBoxOk 24 ⟨111, 113, 4, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_7 :
    sms3_00_evBoxOk 24 ⟨113, 115, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_8 :
    sms3_00_evBoxOk 24 ⟨115, 117, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_9 :
    sms3_00_evBoxOk 24 ⟨117, 119, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_10 :
    sms3_00_evBoxOk 24 ⟨119, 121, 4, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_11 :
    sms3_00_evBoxOk 24 ⟨121, 123, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_12 :
    sms3_00_evBoxOk 24 ⟨123, 125, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_13 :
    sms3_00_evBoxOk 24 ⟨125, 127, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_14 :
    sms3_00_evBoxOk 24 ⟨127, 129, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_15 :
    sms3_00_evBoxOk 24 ⟨129, 131, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_16 :
    sms3_00_evBoxOk 24 ⟨131, 133, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_17 :
    sms3_00_evBoxOk 24 ⟨133, 135, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_18 :
    sms3_00_evBoxOk 24 ⟨135, 137, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_19 :
    sms3_00_evBoxOk 24 ⟨137, 139, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_20 :
    sms3_00_evBoxOk 24 ⟨139, 141, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_21 :
    sms3_00_evBoxOk 24 ⟨141, 143, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_22 :
    sms3_00_evBoxOk 24 ⟨143, 145, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_23 :
    sms3_00_evBoxOk 24 ⟨145, 147, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_24 :
    sms3_00_evBoxOk 24 ⟨147, 149, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_25 :
    sms3_00_evBoxOk 24 ⟨149, 151, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_26 :
    sms3_00_evBoxOk 24 ⟨151, 153, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_27 :
    sms3_00_evBoxOk 24 ⟨153, 155, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_28 :
    sms3_00_evBoxOk 24 ⟨155, 157, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_29 :
    sms3_00_evBoxOk 24 ⟨157, 159, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_30 :
    sms3_00_evBoxOk 24 ⟨159, 161, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_31 :
    sms3_00_evBoxOk 24 ⟨161, 163, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_32 :
    sms3_00_evBoxOk 24 ⟨163, 165, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_33 :
    sms3_00_evBoxOk 24 ⟨165, 167, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_34 :
    sms3_00_evBoxOk 24 ⟨167, 169, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_35 :
    sms3_00_evBoxOk 24 ⟨169, 171, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_36 :
    sms3_00_evBoxOk 24 ⟨171, 173, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_37 :
    sms3_00_evBoxOk 24 ⟨173, 175, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_38 :
    sms3_00_evBoxOk 24 ⟨175, 177, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_39 :
    sms3_00_evBoxOk 24 ⟨177, 179, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_40 :
    sms3_00_evBoxOk 24 ⟨179, 181, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_41 :
    sms3_00_evBoxOk 24 ⟨181, 183, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_42 :
    sms3_00_evBoxOk 24 ⟨183, 185, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_43 :
    sms3_00_evBoxOk 24 ⟨185, 187, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_44 :
    sms3_00_evBoxOk 24 ⟨187, 189, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev24_45 :
    sms3_00_evBoxOk 24 ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
theorem sms3_00_ev24_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      24 48 1 25 1 sms3_00_ev24_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev24_45 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
