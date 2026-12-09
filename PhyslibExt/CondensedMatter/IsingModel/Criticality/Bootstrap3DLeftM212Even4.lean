/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM212Core

/-!
# Mixed Even Continuum Chunk 4 for `[0.5045, 0.5060] x [1.1150, 1.1275]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `lm212` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm212_ev8_0 :
    lm212_evBoxOk 8 ⟨72, 73, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_1 :
    lm212_evBoxOk 8 ⟨73, 74, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_2 :
    lm212_evBoxOk 8 ⟨74, 75, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_3 :
    lm212_evBoxOk 8 ⟨75, 76, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_4 :
    lm212_evBoxOk 8 ⟨76, 77, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_5 :
    lm212_evBoxOk 8 ⟨77, 78, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_6 :
    lm212_evBoxOk 8 ⟨78, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_7 :
    lm212_evBoxOk 8 ⟨79, 80, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_8 :
    lm212_evBoxOk 8 ⟨80, 81, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_9 :
    lm212_evBoxOk 8 ⟨81, 82, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_10 :
    lm212_evBoxOk 8 ⟨82, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_11 :
    lm212_evBoxOk 8 ⟨83, 84, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_12 :
    lm212_evBoxOk 8 ⟨84, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_13 :
    lm212_evBoxOk 8 ⟨85, 86, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_14 :
    lm212_evBoxOk 8 ⟨86, 87, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_15 :
    lm212_evBoxOk 8 ⟨87, 88, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_16 :
    lm212_evBoxOk 8 ⟨88, 89, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_17 :
    lm212_evBoxOk 8 ⟨89, 90, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_18 :
    lm212_evBoxOk 8 ⟨90, 91, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_19 :
    lm212_evBoxOk 8 ⟨91, 92, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_20 :
    lm212_evBoxOk 8 ⟨92, 93, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_21 :
    lm212_evBoxOk 8 ⟨93, 94, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_22 :
    lm212_evBoxOk 8 ⟨94, 95, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_23 :
    lm212_evBoxOk 8 ⟨95, 97, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_24 :
    lm212_evBoxOk 8 ⟨97, 99, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_25 :
    lm212_evBoxOk 8 ⟨99, 101, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_26 :
    lm212_evBoxOk 8 ⟨101, 103, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_27 :
    lm212_evBoxOk 8 ⟨103, 105, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_28 :
    lm212_evBoxOk 8 ⟨105, 107, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_29 :
    lm212_evBoxOk 8 ⟨107, 109, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_30 :
    lm212_evBoxOk 8 ⟨109, 111, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_31 :
    lm212_evBoxOk 8 ⟨111, 113, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_32 :
    lm212_evBoxOk 8 ⟨113, 115, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_33 :
    lm212_evBoxOk 8 ⟨115, 117, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_34 :
    lm212_evBoxOk 8 ⟨117, 119, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_35 :
    lm212_evBoxOk 8 ⟨119, 121, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_36 :
    lm212_evBoxOk 8 ⟨121, 125, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_37 :
    lm212_evBoxOk 8 ⟨125, 129, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_38 :
    lm212_evBoxOk 8 ⟨129, 133, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_39 :
    lm212_evBoxOk 8 ⟨133, 137, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_40 :
    lm212_evBoxOk 8 ⟨137, 141, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_41 :
    lm212_evBoxOk 8 ⟨141, 145, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_42 :
    lm212_evBoxOk 8 ⟨145, 149, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_43 :
    lm212_evBoxOk 8 ⟨149, 153, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_44 :
    lm212_evBoxOk 8 ⟨153, 157, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_45 :
    lm212_evBoxOk 8 ⟨157, 161, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_46 :
    lm212_evBoxOk 8 ⟨161, 165, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_47 :
    lm212_evBoxOk 8 ⟨165, 169, 8, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_48 :
    lm212_evBoxOk 8 ⟨169, 173, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_49 :
    lm212_evBoxOk 8 ⟨173, 177, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_50 :
    lm212_evBoxOk 8 ⟨177, 181, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_51 :
    lm212_evBoxOk 8 ⟨181, 185, 8, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_52 :
    lm212_evBoxOk 8 ⟨185, 193, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_53 :
    lm212_evBoxOk 8 ⟨193, 201, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_54 :
    lm212_evBoxOk 8 ⟨201, 209, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_55 :
    lm212_evBoxOk 8 ⟨209, 217, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_56 :
    lm212_evBoxOk 8 ⟨217, 225, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_57 :
    lm212_evBoxOk 8 ⟨225, 233, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm212_ev8_58 :
    lm212_evBoxOk 8 ⟨233, 241, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev8_59 :
    lm212_evBoxOk 8 ⟨241, 249, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev8_60 :
    lm212_evBoxOk 8 ⟨249, 257, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev8_61 :
    lm212_evBoxOk 8 ⟨257, 265, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev8_62 :
    lm212_evBoxOk 8 ⟨265, 273, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev8_63 :
    lm212_evBoxOk 8 ⟨273, 281, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev8_64 :
    lm212_evBoxOk 8 ⟨281, 289, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev8_65 :
    lm212_evBoxOk 8 ⟨289, 297, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev8_66 :
    lm212_evBoxOk 8 ⟨297, 305, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm212_ev8_67 :
    lm212_evBoxOk 8 ⟨305, 320, 8, 1, 1, 1⟩ = true := by
  decide +kernel
theorem lm212_ev8_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm212_m11 lm212_m12 lm212_m22
      lm212_m11Col lm212_m12Col lm212_m22Col
      lm212_hsI lm212_hσI lm212_heI
      8 40 1 9 1 lm212_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm212_ev8_67 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
