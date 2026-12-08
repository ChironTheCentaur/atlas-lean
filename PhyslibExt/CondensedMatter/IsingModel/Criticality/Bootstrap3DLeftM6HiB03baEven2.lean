/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB03baCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5120, 0.5145] x [1.181250, 1.190625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm6HiB03ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB03ba_ev4_0 :
    lm6HiB03ba_evBoxOk 4 ⟨80, 81, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_1 :
    lm6HiB03ba_evBoxOk 4 ⟨81, 82, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_2 :
    lm6HiB03ba_evBoxOk 4 ⟨82, 83, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_3 :
    lm6HiB03ba_evBoxOk 4 ⟨83, 84, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_4 :
    lm6HiB03ba_evBoxOk 4 ⟨84, 85, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_5 :
    lm6HiB03ba_evBoxOk 4 ⟨85, 86, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_6 :
    lm6HiB03ba_evBoxOk 4 ⟨86, 87, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_7 :
    lm6HiB03ba_evBoxOk 4 ⟨87, 88, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_8 :
    lm6HiB03ba_evBoxOk 4 ⟨88, 89, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_9 :
    lm6HiB03ba_evBoxOk 4 ⟨89, 90, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_10 :
    lm6HiB03ba_evBoxOk 4 ⟨90, 91, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_11 :
    lm6HiB03ba_evBoxOk 4 ⟨91, 92, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_12 :
    lm6HiB03ba_evBoxOk 4 ⟨92, 93, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_13 :
    lm6HiB03ba_evBoxOk 4 ⟨93, 94, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_14 :
    lm6HiB03ba_evBoxOk 4 ⟨94, 95, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_15 :
    lm6HiB03ba_evBoxOk 4 ⟨95, 97, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_16 :
    lm6HiB03ba_evBoxOk 4 ⟨97, 99, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_17 :
    lm6HiB03ba_evBoxOk 4 ⟨99, 101, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_18 :
    lm6HiB03ba_evBoxOk 4 ⟨101, 103, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_19 :
    lm6HiB03ba_evBoxOk 4 ⟨103, 105, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_20 :
    lm6HiB03ba_evBoxOk 4 ⟨105, 107, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_21 :
    lm6HiB03ba_evBoxOk 4 ⟨107, 109, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_22 :
    lm6HiB03ba_evBoxOk 4 ⟨109, 111, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_23 :
    lm6HiB03ba_evBoxOk 4 ⟨111, 113, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_24 :
    lm6HiB03ba_evBoxOk 4 ⟨113, 115, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_25 :
    lm6HiB03ba_evBoxOk 4 ⟨115, 117, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_26 :
    lm6HiB03ba_evBoxOk 4 ⟨117, 119, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_27 :
    lm6HiB03ba_evBoxOk 4 ⟨119, 121, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_28 :
    lm6HiB03ba_evBoxOk 4 ⟨121, 123, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_29 :
    lm6HiB03ba_evBoxOk 4 ⟨123, 125, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_30 :
    lm6HiB03ba_evBoxOk 4 ⟨125, 127, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_31 :
    lm6HiB03ba_evBoxOk 4 ⟨127, 129, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_32 :
    lm6HiB03ba_evBoxOk 4 ⟨129, 133, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_33 :
    lm6HiB03ba_evBoxOk 4 ⟨133, 137, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_34 :
    lm6HiB03ba_evBoxOk 4 ⟨137, 141, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_35 :
    lm6HiB03ba_evBoxOk 4 ⟨141, 145, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_36 :
    lm6HiB03ba_evBoxOk 4 ⟨145, 149, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_37 :
    lm6HiB03ba_evBoxOk 4 ⟨149, 153, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_38 :
    lm6HiB03ba_evBoxOk 4 ⟨153, 161, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_39 :
    lm6HiB03ba_evBoxOk 4 ⟨161, 169, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_40 :
    lm6HiB03ba_evBoxOk 4 ⟨169, 177, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_41 :
    lm6HiB03ba_evBoxOk 4 ⟨177, 185, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_42 :
    lm6HiB03ba_evBoxOk 4 ⟨185, 193, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_43 :
    lm6HiB03ba_evBoxOk 4 ⟨193, 201, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_44 :
    lm6HiB03ba_evBoxOk 4 ⟨201, 209, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_45 :
    lm6HiB03ba_evBoxOk 4 ⟨209, 225, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_46 :
    lm6HiB03ba_evBoxOk 4 ⟨225, 241, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_47 :
    lm6HiB03ba_evBoxOk 4 ⟨241, 257, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_48 :
    lm6HiB03ba_evBoxOk 4 ⟨257, 273, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_49 :
    lm6HiB03ba_evBoxOk 4 ⟨273, 289, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_50 :
    lm6HiB03ba_evBoxOk 4 ⟨289, 305, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_51 :
    lm6HiB03ba_evBoxOk 4 ⟨305, 321, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_52 :
    lm6HiB03ba_evBoxOk 4 ⟨321, 337, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_53 :
    lm6HiB03ba_evBoxOk 4 ⟨337, 369, 16, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_54 :
    lm6HiB03ba_evBoxOk 4 ⟨369, 401, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_55 :
    lm6HiB03ba_evBoxOk 4 ⟨401, 433, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_56 :
    lm6HiB03ba_evBoxOk 4 ⟨433, 465, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_57 :
    lm6HiB03ba_evBoxOk 4 ⟨465, 497, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_58 :
    lm6HiB03ba_evBoxOk 4 ⟨497, 529, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_59 :
    lm6HiB03ba_evBoxOk 4 ⟨529, 561, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_60 :
    lm6HiB03ba_evBoxOk 4 ⟨561, 593, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB03ba_ev4_61 :
    lm6HiB03ba_evBoxOk 4 ⟨593, 640, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB03ba_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB03ba_m11 lm6HiB03ba_m12 lm6HiB03ba_m22
      lm6HiB03ba_m11Col lm6HiB03ba_m12Col lm6HiB03ba_m22Col
      lm6HiB03ba_hsI lm6HiB03ba_hσI lm6HiB03ba_heI
      4 40 1 5 1 lm6HiB03ba_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB03ba_ev4_61 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
