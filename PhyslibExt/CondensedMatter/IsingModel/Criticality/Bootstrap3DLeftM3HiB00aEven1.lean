/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB00aCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5060, 0.5090] x [1.0250, 1.0562]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm3HiB00a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB00a_ev2_0 :
    lm3HiB00a_evBoxOk 2 ⟨48, 49, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_1 :
    lm3HiB00a_evBoxOk 2 ⟨49, 51, 16, 15, 5, 2⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_2 :
    lm3HiB00a_evBoxOk 2 ⟨51, 53, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_3 :
    lm3HiB00a_evBoxOk 2 ⟨53, 55, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_4 :
    lm3HiB00a_evBoxOk 2 ⟨55, 57, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_5 :
    lm3HiB00a_evBoxOk 2 ⟨57, 59, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_6 :
    lm3HiB00a_evBoxOk 2 ⟨59, 61, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_7 :
    lm3HiB00a_evBoxOk 2 ⟨61, 63, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_8 :
    lm3HiB00a_evBoxOk 2 ⟨63, 65, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_9 :
    lm3HiB00a_evBoxOk 2 ⟨65, 67, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_10 :
    lm3HiB00a_evBoxOk 2 ⟨67, 69, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_11 :
    lm3HiB00a_evBoxOk 2 ⟨69, 71, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_12 :
    lm3HiB00a_evBoxOk 2 ⟨71, 73, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_13 :
    lm3HiB00a_evBoxOk 2 ⟨73, 75, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_14 :
    lm3HiB00a_evBoxOk 2 ⟨75, 77, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_15 :
    lm3HiB00a_evBoxOk 2 ⟨77, 79, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_16 :
    lm3HiB00a_evBoxOk 2 ⟨79, 81, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_17 :
    lm3HiB00a_evBoxOk 2 ⟨81, 83, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_18 :
    lm3HiB00a_evBoxOk 2 ⟨83, 85, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_19 :
    lm3HiB00a_evBoxOk 2 ⟨85, 87, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_20 :
    lm3HiB00a_evBoxOk 2 ⟨87, 89, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_21 :
    lm3HiB00a_evBoxOk 2 ⟨89, 91, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_22 :
    lm3HiB00a_evBoxOk 2 ⟨91, 93, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_23 :
    lm3HiB00a_evBoxOk 2 ⟨93, 95, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_24 :
    lm3HiB00a_evBoxOk 2 ⟨95, 99, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_25 :
    lm3HiB00a_evBoxOk 2 ⟨99, 103, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_26 :
    lm3HiB00a_evBoxOk 2 ⟨103, 107, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_27 :
    lm3HiB00a_evBoxOk 2 ⟨107, 111, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_28 :
    lm3HiB00a_evBoxOk 2 ⟨111, 115, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_29 :
    lm3HiB00a_evBoxOk 2 ⟨115, 119, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_30 :
    lm3HiB00a_evBoxOk 2 ⟨119, 123, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_31 :
    lm3HiB00a_evBoxOk 2 ⟨123, 131, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_32 :
    lm3HiB00a_evBoxOk 2 ⟨131, 139, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_33 :
    lm3HiB00a_evBoxOk 2 ⟨139, 147, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_34 :
    lm3HiB00a_evBoxOk 2 ⟨147, 155, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_35 :
    lm3HiB00a_evBoxOk 2 ⟨155, 163, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_36 :
    lm3HiB00a_evBoxOk 2 ⟨163, 171, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_37 :
    lm3HiB00a_evBoxOk 2 ⟨171, 179, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_38 :
    lm3HiB00a_evBoxOk 2 ⟨179, 187, 16, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_39 :
    lm3HiB00a_evBoxOk 2 ⟨187, 203, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_40 :
    lm3HiB00a_evBoxOk 2 ⟨203, 219, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_41 :
    lm3HiB00a_evBoxOk 2 ⟨219, 235, 16, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_42 :
    lm3HiB00a_evBoxOk 2 ⟨235, 251, 16, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_43 :
    lm3HiB00a_evBoxOk 2 ⟨251, 267, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_44 :
    lm3HiB00a_evBoxOk 2 ⟨267, 283, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_45 :
    lm3HiB00a_evBoxOk 2 ⟨283, 299, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_46 :
    lm3HiB00a_evBoxOk 2 ⟨299, 331, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_47 :
    lm3HiB00a_evBoxOk 2 ⟨331, 363, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_48 :
    lm3HiB00a_evBoxOk 2 ⟨363, 395, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_49 :
    lm3HiB00a_evBoxOk 2 ⟨395, 427, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_50 :
    lm3HiB00a_evBoxOk 2 ⟨427, 459, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB00a_ev2_51 :
    lm3HiB00a_evBoxOk 2 ⟨459, 512, 16, 2, 2, 1⟩ = true := by
  decide +kernel
theorem lm3HiB00a_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB00a_m11 lm3HiB00a_m12 lm3HiB00a_m22
      lm3HiB00a_m11Col lm3HiB00a_m12Col lm3HiB00a_m22Col
      lm3HiB00a_hsI lm3HiB00a_hσI lm3HiB00a_heI
      2 32 1 3 1 lm3HiB00a_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB00a_ev2_51 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
