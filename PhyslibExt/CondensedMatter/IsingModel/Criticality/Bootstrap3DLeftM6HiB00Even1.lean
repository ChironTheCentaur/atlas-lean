/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB00Core

/-!
# Mixed Even Continuum Chunk 1 for `[0.5120, 0.5145] x [1.05000, 1.08750]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm6HiB00` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB00_ev2_0 :
    lm6HiB00_evBoxOk 2 ⟨48, 49, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_1 :
    lm6HiB00_evBoxOk 2 ⟨49, 51, 16, 19, 5, 2⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_2 :
    lm6HiB00_evBoxOk 2 ⟨51, 53, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_3 :
    lm6HiB00_evBoxOk 2 ⟨53, 55, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_4 :
    lm6HiB00_evBoxOk 2 ⟨55, 57, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_5 :
    lm6HiB00_evBoxOk 2 ⟨57, 59, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_6 :
    lm6HiB00_evBoxOk 2 ⟨59, 61, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_7 :
    lm6HiB00_evBoxOk 2 ⟨61, 63, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_8 :
    lm6HiB00_evBoxOk 2 ⟨63, 65, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_9 :
    lm6HiB00_evBoxOk 2 ⟨65, 67, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_10 :
    lm6HiB00_evBoxOk 2 ⟨67, 69, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_11 :
    lm6HiB00_evBoxOk 2 ⟨69, 71, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_12 :
    lm6HiB00_evBoxOk 2 ⟨71, 73, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_13 :
    lm6HiB00_evBoxOk 2 ⟨73, 75, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_14 :
    lm6HiB00_evBoxOk 2 ⟨75, 77, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_15 :
    lm6HiB00_evBoxOk 2 ⟨77, 79, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_16 :
    lm6HiB00_evBoxOk 2 ⟨79, 81, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_17 :
    lm6HiB00_evBoxOk 2 ⟨81, 83, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_18 :
    lm6HiB00_evBoxOk 2 ⟨83, 85, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_19 :
    lm6HiB00_evBoxOk 2 ⟨85, 87, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_20 :
    lm6HiB00_evBoxOk 2 ⟨87, 89, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_21 :
    lm6HiB00_evBoxOk 2 ⟨89, 91, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_22 :
    lm6HiB00_evBoxOk 2 ⟨91, 93, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_23 :
    lm6HiB00_evBoxOk 2 ⟨93, 97, 16, 18, 5, 2⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_24 :
    lm6HiB00_evBoxOk 2 ⟨97, 101, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_25 :
    lm6HiB00_evBoxOk 2 ⟨101, 105, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_26 :
    lm6HiB00_evBoxOk 2 ⟨105, 109, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_27 :
    lm6HiB00_evBoxOk 2 ⟨109, 113, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_28 :
    lm6HiB00_evBoxOk 2 ⟨113, 117, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_29 :
    lm6HiB00_evBoxOk 2 ⟨117, 121, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_30 :
    lm6HiB00_evBoxOk 2 ⟨121, 125, 16, 17, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_31 :
    lm6HiB00_evBoxOk 2 ⟨125, 133, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_32 :
    lm6HiB00_evBoxOk 2 ⟨133, 141, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_33 :
    lm6HiB00_evBoxOk 2 ⟨141, 149, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_34 :
    lm6HiB00_evBoxOk 2 ⟨149, 157, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_35 :
    lm6HiB00_evBoxOk 2 ⟨157, 165, 16, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_36 :
    lm6HiB00_evBoxOk 2 ⟨165, 173, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_37 :
    lm6HiB00_evBoxOk 2 ⟨173, 181, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_38 :
    lm6HiB00_evBoxOk 2 ⟨181, 189, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_39 :
    lm6HiB00_evBoxOk 2 ⟨189, 205, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_40 :
    lm6HiB00_evBoxOk 2 ⟨205, 221, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_41 :
    lm6HiB00_evBoxOk 2 ⟨221, 237, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_42 :
    lm6HiB00_evBoxOk 2 ⟨237, 253, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_43 :
    lm6HiB00_evBoxOk 2 ⟨253, 269, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_44 :
    lm6HiB00_evBoxOk 2 ⟨269, 285, 16, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_45 :
    lm6HiB00_evBoxOk 2 ⟨285, 301, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_46 :
    lm6HiB00_evBoxOk 2 ⟨301, 317, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_47 :
    lm6HiB00_evBoxOk 2 ⟨317, 349, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_48 :
    lm6HiB00_evBoxOk 2 ⟨349, 381, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_49 :
    lm6HiB00_evBoxOk 2 ⟨381, 413, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_50 :
    lm6HiB00_evBoxOk 2 ⟨413, 445, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_51 :
    lm6HiB00_evBoxOk 2 ⟨445, 477, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_52 :
    lm6HiB00_evBoxOk 2 ⟨477, 509, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_53 :
    lm6HiB00_evBoxOk 2 ⟨509, 541, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_54 :
    lm6HiB00_evBoxOk 2 ⟨541, 573, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_55 :
    lm6HiB00_evBoxOk 2 ⟨573, 637, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB00_ev2_56 :
    lm6HiB00_evBoxOk 2 ⟨637, 640, 16, 1, 0, 0⟩ = true := by
  decide +kernel
theorem lm6HiB00_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB00_m11 lm6HiB00_m12 lm6HiB00_m22
      lm6HiB00_m11Col lm6HiB00_m12Col lm6HiB00_m22Col
      lm6HiB00_hsI lm6HiB00_hσI lm6HiB00_heI
      2 40 1 3 1 lm6HiB00_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB00_ev2_56 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
