/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB13aCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5145, 0.5170] x [1.1625, 1.18125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm6HiB13a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB13a_ev4_0 :
    lm6HiB13a_evBoxOk 4 ⟨160, 161, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_1 :
    lm6HiB13a_evBoxOk 4 ⟨161, 163, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_2 :
    lm6HiB13a_evBoxOk 4 ⟨163, 165, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_3 :
    lm6HiB13a_evBoxOk 4 ⟨165, 167, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_4 :
    lm6HiB13a_evBoxOk 4 ⟨167, 169, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_5 :
    lm6HiB13a_evBoxOk 4 ⟨169, 171, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_6 :
    lm6HiB13a_evBoxOk 4 ⟨171, 173, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_7 :
    lm6HiB13a_evBoxOk 4 ⟨173, 175, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_8 :
    lm6HiB13a_evBoxOk 4 ⟨175, 177, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_9 :
    lm6HiB13a_evBoxOk 4 ⟨177, 179, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_10 :
    lm6HiB13a_evBoxOk 4 ⟨179, 181, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_11 :
    lm6HiB13a_evBoxOk 4 ⟨181, 183, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_12 :
    lm6HiB13a_evBoxOk 4 ⟨183, 185, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_13 :
    lm6HiB13a_evBoxOk 4 ⟨185, 189, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_14 :
    lm6HiB13a_evBoxOk 4 ⟨189, 193, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_15 :
    lm6HiB13a_evBoxOk 4 ⟨193, 197, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_16 :
    lm6HiB13a_evBoxOk 4 ⟨197, 201, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_17 :
    lm6HiB13a_evBoxOk 4 ⟨201, 205, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_18 :
    lm6HiB13a_evBoxOk 4 ⟨205, 209, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_19 :
    lm6HiB13a_evBoxOk 4 ⟨209, 213, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_20 :
    lm6HiB13a_evBoxOk 4 ⟨213, 217, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_21 :
    lm6HiB13a_evBoxOk 4 ⟨217, 221, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_22 :
    lm6HiB13a_evBoxOk 4 ⟨221, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_23 :
    lm6HiB13a_evBoxOk 4 ⟨225, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_24 :
    lm6HiB13a_evBoxOk 4 ⟨229, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_25 :
    lm6HiB13a_evBoxOk 4 ⟨233, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_26 :
    lm6HiB13a_evBoxOk 4 ⟨237, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_27 :
    lm6HiB13a_evBoxOk 4 ⟨241, 245, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_28 :
    lm6HiB13a_evBoxOk 4 ⟨245, 249, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_29 :
    lm6HiB13a_evBoxOk 4 ⟨249, 253, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_30 :
    lm6HiB13a_evBoxOk 4 ⟨253, 257, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_31 :
    lm6HiB13a_evBoxOk 4 ⟨257, 265, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_32 :
    lm6HiB13a_evBoxOk 4 ⟨265, 273, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_33 :
    lm6HiB13a_evBoxOk 4 ⟨273, 281, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_34 :
    lm6HiB13a_evBoxOk 4 ⟨281, 289, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_35 :
    lm6HiB13a_evBoxOk 4 ⟨289, 297, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_36 :
    lm6HiB13a_evBoxOk 4 ⟨297, 305, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_37 :
    lm6HiB13a_evBoxOk 4 ⟨305, 321, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_38 :
    lm6HiB13a_evBoxOk 4 ⟨321, 337, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_39 :
    lm6HiB13a_evBoxOk 4 ⟨337, 353, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_40 :
    lm6HiB13a_evBoxOk 4 ⟨353, 369, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_41 :
    lm6HiB13a_evBoxOk 4 ⟨369, 385, 32, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_42 :
    lm6HiB13a_evBoxOk 4 ⟨385, 401, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_43 :
    lm6HiB13a_evBoxOk 4 ⟨401, 417, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_44 :
    lm6HiB13a_evBoxOk 4 ⟨417, 449, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_45 :
    lm6HiB13a_evBoxOk 4 ⟨449, 481, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_46 :
    lm6HiB13a_evBoxOk 4 ⟨481, 513, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_47 :
    lm6HiB13a_evBoxOk 4 ⟨513, 545, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_48 :
    lm6HiB13a_evBoxOk 4 ⟨545, 577, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_49 :
    lm6HiB13a_evBoxOk 4 ⟨577, 609, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_50 :
    lm6HiB13a_evBoxOk 4 ⟨609, 641, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_51 :
    lm6HiB13a_evBoxOk 4 ⟨641, 673, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_52 :
    lm6HiB13a_evBoxOk 4 ⟨673, 737, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_53 :
    lm6HiB13a_evBoxOk 4 ⟨737, 801, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_54 :
    lm6HiB13a_evBoxOk 4 ⟨801, 865, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_55 :
    lm6HiB13a_evBoxOk 4 ⟨865, 929, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_56 :
    lm6HiB13a_evBoxOk 4 ⟨929, 993, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_57 :
    lm6HiB13a_evBoxOk 4 ⟨993, 1057, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_58 :
    lm6HiB13a_evBoxOk 4 ⟨1057, 1121, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_59 :
    lm6HiB13a_evBoxOk 4 ⟨1121, 1185, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB13a_ev4_60 :
    lm6HiB13a_evBoxOk 4 ⟨1185, 1280, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB13a_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB13a_m11 lm6HiB13a_m12 lm6HiB13a_m22
      lm6HiB13a_m11Col lm6HiB13a_m12Col lm6HiB13a_m22Col
      lm6HiB13a_hsI lm6HiB13a_hσI lm6HiB13a_heI
      4 40 1 5 1 lm6HiB13a_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB13a_ev4_60 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
