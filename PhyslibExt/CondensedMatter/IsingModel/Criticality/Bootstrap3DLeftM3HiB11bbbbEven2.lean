/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11bbbbCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5105, 0.5120] x [1.142187, 1.150000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm3HiB11bbbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB11bbbb_ev4_0 :
    lm3HiB11bbbb_evBoxOk 4 ⟨80, 81, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_1 :
    lm3HiB11bbbb_evBoxOk 4 ⟨81, 82, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_2 :
    lm3HiB11bbbb_evBoxOk 4 ⟨82, 83, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_3 :
    lm3HiB11bbbb_evBoxOk 4 ⟨83, 84, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_4 :
    lm3HiB11bbbb_evBoxOk 4 ⟨84, 85, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_5 :
    lm3HiB11bbbb_evBoxOk 4 ⟨85, 86, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_6 :
    lm3HiB11bbbb_evBoxOk 4 ⟨86, 87, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_7 :
    lm3HiB11bbbb_evBoxOk 4 ⟨87, 89, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_8 :
    lm3HiB11bbbb_evBoxOk 4 ⟨89, 91, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_9 :
    lm3HiB11bbbb_evBoxOk 4 ⟨91, 93, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_10 :
    lm3HiB11bbbb_evBoxOk 4 ⟨93, 95, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_11 :
    lm3HiB11bbbb_evBoxOk 4 ⟨95, 97, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_12 :
    lm3HiB11bbbb_evBoxOk 4 ⟨97, 99, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_13 :
    lm3HiB11bbbb_evBoxOk 4 ⟨99, 101, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_14 :
    lm3HiB11bbbb_evBoxOk 4 ⟨101, 103, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_15 :
    lm3HiB11bbbb_evBoxOk 4 ⟨103, 105, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_16 :
    lm3HiB11bbbb_evBoxOk 4 ⟨105, 107, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_17 :
    lm3HiB11bbbb_evBoxOk 4 ⟨107, 109, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_18 :
    lm3HiB11bbbb_evBoxOk 4 ⟨109, 111, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_19 :
    lm3HiB11bbbb_evBoxOk 4 ⟨111, 113, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_20 :
    lm3HiB11bbbb_evBoxOk 4 ⟨113, 115, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_21 :
    lm3HiB11bbbb_evBoxOk 4 ⟨115, 117, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_22 :
    lm3HiB11bbbb_evBoxOk 4 ⟨117, 119, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_23 :
    lm3HiB11bbbb_evBoxOk 4 ⟨119, 121, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_24 :
    lm3HiB11bbbb_evBoxOk 4 ⟨121, 125, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_25 :
    lm3HiB11bbbb_evBoxOk 4 ⟨125, 129, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_26 :
    lm3HiB11bbbb_evBoxOk 4 ⟨129, 133, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_27 :
    lm3HiB11bbbb_evBoxOk 4 ⟨133, 137, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_28 :
    lm3HiB11bbbb_evBoxOk 4 ⟨137, 141, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_29 :
    lm3HiB11bbbb_evBoxOk 4 ⟨141, 145, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_30 :
    lm3HiB11bbbb_evBoxOk 4 ⟨145, 149, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_31 :
    lm3HiB11bbbb_evBoxOk 4 ⟨149, 153, 16, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_32 :
    lm3HiB11bbbb_evBoxOk 4 ⟨153, 161, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_33 :
    lm3HiB11bbbb_evBoxOk 4 ⟨161, 169, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_34 :
    lm3HiB11bbbb_evBoxOk 4 ⟨169, 177, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_35 :
    lm3HiB11bbbb_evBoxOk 4 ⟨177, 185, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_36 :
    lm3HiB11bbbb_evBoxOk 4 ⟨185, 193, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_37 :
    lm3HiB11bbbb_evBoxOk 4 ⟨193, 201, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_38 :
    lm3HiB11bbbb_evBoxOk 4 ⟨201, 209, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_39 :
    lm3HiB11bbbb_evBoxOk 4 ⟨209, 225, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_40 :
    lm3HiB11bbbb_evBoxOk 4 ⟨225, 241, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_41 :
    lm3HiB11bbbb_evBoxOk 4 ⟨241, 257, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_42 :
    lm3HiB11bbbb_evBoxOk 4 ⟨257, 273, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_43 :
    lm3HiB11bbbb_evBoxOk 4 ⟨273, 289, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_44 :
    lm3HiB11bbbb_evBoxOk 4 ⟨289, 305, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_45 :
    lm3HiB11bbbb_evBoxOk 4 ⟨305, 321, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_46 :
    lm3HiB11bbbb_evBoxOk 4 ⟨321, 353, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_47 :
    lm3HiB11bbbb_evBoxOk 4 ⟨353, 385, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_48 :
    lm3HiB11bbbb_evBoxOk 4 ⟨385, 417, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_49 :
    lm3HiB11bbbb_evBoxOk 4 ⟨417, 449, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_50 :
    lm3HiB11bbbb_evBoxOk 4 ⟨449, 481, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_51 :
    lm3HiB11bbbb_evBoxOk 4 ⟨481, 513, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_52 :
    lm3HiB11bbbb_evBoxOk 4 ⟨513, 545, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_53 :
    lm3HiB11bbbb_evBoxOk 4 ⟨545, 577, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbbb_ev4_54 :
    lm3HiB11bbbb_evBoxOk 4 ⟨577, 640, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiB11bbbb_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbbb_m11 lm3HiB11bbbb_m12 lm3HiB11bbbb_m22
      lm3HiB11bbbb_m11Col lm3HiB11bbbb_m12Col lm3HiB11bbbb_m22Col
      lm3HiB11bbbb_hsI lm3HiB11bbbb_hσI lm3HiB11bbbb_heI
      4 40 1 5 1 lm3HiB11bbbb_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbbb_ev4_54 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
