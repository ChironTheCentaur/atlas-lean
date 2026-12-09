/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap03Core

/-!
# Mixed Even Continuum Chunk 4 for `[0.501875, 0.5030] x [1.1185, 1.1290]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `lm1Cap03` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Cap03_ev8_0 :
    lm1Cap03_evBoxOk 8 ⟨36, 37, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_1 :
    lm1Cap03_evBoxOk 8 ⟨37, 38, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_2 :
    lm1Cap03_evBoxOk 8 ⟨38, 39, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_3 :
    lm1Cap03_evBoxOk 8 ⟨39, 40, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_4 :
    lm1Cap03_evBoxOk 8 ⟨40, 41, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_5 :
    lm1Cap03_evBoxOk 8 ⟨82, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_6 :
    lm1Cap03_evBoxOk 8 ⟨83, 84, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_7 :
    lm1Cap03_evBoxOk 8 ⟨84, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_8 :
    lm1Cap03_evBoxOk 8 ⟨85, 86, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_9 :
    lm1Cap03_evBoxOk 8 ⟨86, 87, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_10 :
    lm1Cap03_evBoxOk 8 ⟨87, 88, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_11 :
    lm1Cap03_evBoxOk 8 ⟨88, 89, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_12 :
    lm1Cap03_evBoxOk 8 ⟨89, 90, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_13 :
    lm1Cap03_evBoxOk 8 ⟨90, 91, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_14 :
    lm1Cap03_evBoxOk 8 ⟨91, 92, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_15 :
    lm1Cap03_evBoxOk 8 ⟨92, 93, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_16 :
    lm1Cap03_evBoxOk 8 ⟨93, 94, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_17 :
    lm1Cap03_evBoxOk 8 ⟨94, 95, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_18 :
    lm1Cap03_evBoxOk 8 ⟨95, 96, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_19 :
    lm1Cap03_evBoxOk 8 ⟨96, 97, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_20 :
    lm1Cap03_evBoxOk 8 ⟨97, 98, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_21 :
    lm1Cap03_evBoxOk 8 ⟨98, 99, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_22 :
    lm1Cap03_evBoxOk 8 ⟨99, 101, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_23 :
    lm1Cap03_evBoxOk 8 ⟨101, 103, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_24 :
    lm1Cap03_evBoxOk 8 ⟨103, 105, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_25 :
    lm1Cap03_evBoxOk 8 ⟨105, 107, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_26 :
    lm1Cap03_evBoxOk 8 ⟨107, 109, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_27 :
    lm1Cap03_evBoxOk 8 ⟨109, 111, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_28 :
    lm1Cap03_evBoxOk 8 ⟨111, 113, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_29 :
    lm1Cap03_evBoxOk 8 ⟨113, 115, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_30 :
    lm1Cap03_evBoxOk 8 ⟨115, 117, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_31 :
    lm1Cap03_evBoxOk 8 ⟨117, 119, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_32 :
    lm1Cap03_evBoxOk 8 ⟨119, 121, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_33 :
    lm1Cap03_evBoxOk 8 ⟨121, 125, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_34 :
    lm1Cap03_evBoxOk 8 ⟨125, 129, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_35 :
    lm1Cap03_evBoxOk 8 ⟨129, 133, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_36 :
    lm1Cap03_evBoxOk 8 ⟨133, 137, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_37 :
    lm1Cap03_evBoxOk 8 ⟨137, 141, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_38 :
    lm1Cap03_evBoxOk 8 ⟨141, 145, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_39 :
    lm1Cap03_evBoxOk 8 ⟨145, 149, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_40 :
    lm1Cap03_evBoxOk 8 ⟨149, 153, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_41 :
    lm1Cap03_evBoxOk 8 ⟨153, 157, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_42 :
    lm1Cap03_evBoxOk 8 ⟨157, 161, 8, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_43 :
    lm1Cap03_evBoxOk 8 ⟨161, 165, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_44 :
    lm1Cap03_evBoxOk 8 ⟨165, 169, 8, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_45 :
    lm1Cap03_evBoxOk 8 ⟨169, 177, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_46 :
    lm1Cap03_evBoxOk 8 ⟨177, 185, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_47 :
    lm1Cap03_evBoxOk 8 ⟨185, 193, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_48 :
    lm1Cap03_evBoxOk 8 ⟨193, 201, 8, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_49 :
    lm1Cap03_evBoxOk 8 ⟨201, 209, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_50 :
    lm1Cap03_evBoxOk 8 ⟨209, 217, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_51 :
    lm1Cap03_evBoxOk 8 ⟨217, 225, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_52 :
    lm1Cap03_evBoxOk 8 ⟨225, 233, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_53 :
    lm1Cap03_evBoxOk 8 ⟨233, 241, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_54 :
    lm1Cap03_evBoxOk 8 ⟨241, 249, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_55 :
    lm1Cap03_evBoxOk 8 ⟨249, 257, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_56 :
    lm1Cap03_evBoxOk 8 ⟨257, 265, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_57 :
    lm1Cap03_evBoxOk 8 ⟨265, 273, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_58 :
    lm1Cap03_evBoxOk 8 ⟨273, 281, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_59 :
    lm1Cap03_evBoxOk 8 ⟨281, 297, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_60 :
    lm1Cap03_evBoxOk 8 ⟨594, 617, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1Cap03_ev8_61 :
    lm1Cap03_evBoxOk 8 ⟨617, 640, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1Cap03_ev8_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap03_m11 lm1Cap03_m12 lm1Cap03_m22
      lm1Cap03_m11Col lm1Cap03_m12Col lm1Cap03_m22Col
      lm1Cap03_hsI lm1Cap03_hσI lm1Cap03_heI
      8 40 1 9 1 lm1Cap03_ev8_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Cap03_ev8_61 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
