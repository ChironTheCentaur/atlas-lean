/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiB11Core

/-!
# Mixed Even Continuum Chunk 2 for `[0.5145, 0.5170] x [1.08750, 1.12500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm6HiB11` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiB11_ev4_0 :
    lm6HiB11_evBoxOk 4 ⟨160, 161, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_1 :
    lm6HiB11_evBoxOk 4 ⟨161, 163, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_2 :
    lm6HiB11_evBoxOk 4 ⟨163, 165, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_3 :
    lm6HiB11_evBoxOk 4 ⟨165, 167, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_4 :
    lm6HiB11_evBoxOk 4 ⟨167, 169, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_5 :
    lm6HiB11_evBoxOk 4 ⟨169, 173, 32, 18, 5, 2⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_6 :
    lm6HiB11_evBoxOk 4 ⟨173, 177, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_7 :
    lm6HiB11_evBoxOk 4 ⟨177, 181, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_8 :
    lm6HiB11_evBoxOk 4 ⟨181, 185, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_9 :
    lm6HiB11_evBoxOk 4 ⟨185, 189, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_10 :
    lm6HiB11_evBoxOk 4 ⟨189, 193, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_11 :
    lm6HiB11_evBoxOk 4 ⟨193, 197, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_12 :
    lm6HiB11_evBoxOk 4 ⟨197, 201, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_13 :
    lm6HiB11_evBoxOk 4 ⟨201, 205, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_14 :
    lm6HiB11_evBoxOk 4 ⟨205, 209, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_15 :
    lm6HiB11_evBoxOk 4 ⟨209, 213, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_16 :
    lm6HiB11_evBoxOk 4 ⟨213, 217, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_17 :
    lm6HiB11_evBoxOk 4 ⟨217, 221, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_18 :
    lm6HiB11_evBoxOk 4 ⟨221, 225, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_19 :
    lm6HiB11_evBoxOk 4 ⟨225, 229, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_20 :
    lm6HiB11_evBoxOk 4 ⟨229, 237, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_21 :
    lm6HiB11_evBoxOk 4 ⟨237, 245, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_22 :
    lm6HiB11_evBoxOk 4 ⟨245, 253, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_23 :
    lm6HiB11_evBoxOk 4 ⟨253, 261, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_24 :
    lm6HiB11_evBoxOk 4 ⟨261, 269, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_25 :
    lm6HiB11_evBoxOk 4 ⟨269, 277, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_26 :
    lm6HiB11_evBoxOk 4 ⟨277, 285, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_27 :
    lm6HiB11_evBoxOk 4 ⟨285, 293, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_28 :
    lm6HiB11_evBoxOk 4 ⟨293, 301, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_29 :
    lm6HiB11_evBoxOk 4 ⟨301, 317, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_30 :
    lm6HiB11_evBoxOk 4 ⟨317, 333, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_31 :
    lm6HiB11_evBoxOk 4 ⟨333, 349, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_32 :
    lm6HiB11_evBoxOk 4 ⟨349, 365, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_33 :
    lm6HiB11_evBoxOk 4 ⟨365, 381, 32, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_34 :
    lm6HiB11_evBoxOk 4 ⟨381, 397, 32, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_35 :
    lm6HiB11_evBoxOk 4 ⟨397, 413, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_36 :
    lm6HiB11_evBoxOk 4 ⟨413, 445, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_37 :
    lm6HiB11_evBoxOk 4 ⟨445, 477, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_38 :
    lm6HiB11_evBoxOk 4 ⟨477, 509, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_39 :
    lm6HiB11_evBoxOk 4 ⟨509, 541, 32, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_40 :
    lm6HiB11_evBoxOk 4 ⟨541, 573, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_41 :
    lm6HiB11_evBoxOk 4 ⟨573, 605, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_42 :
    lm6HiB11_evBoxOk 4 ⟨605, 637, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_43 :
    lm6HiB11_evBoxOk 4 ⟨637, 669, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_44 :
    lm6HiB11_evBoxOk 4 ⟨669, 733, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_45 :
    lm6HiB11_evBoxOk 4 ⟨733, 797, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_46 :
    lm6HiB11_evBoxOk 4 ⟨797, 861, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_47 :
    lm6HiB11_evBoxOk 4 ⟨861, 925, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_48 :
    lm6HiB11_evBoxOk 4 ⟨925, 989, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_49 :
    lm6HiB11_evBoxOk 4 ⟨989, 1053, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_50 :
    lm6HiB11_evBoxOk 4 ⟨1053, 1117, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_51 :
    lm6HiB11_evBoxOk 4 ⟨1117, 1181, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6HiB11_ev4_52 :
    lm6HiB11_evBoxOk 4 ⟨1181, 1280, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm6HiB11_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiB11_m11 lm6HiB11_m12 lm6HiB11_m22
      lm6HiB11_m11Col lm6HiB11_m12Col lm6HiB11_m22Col
      lm6HiB11_hsI lm6HiB11_hσI lm6HiB11_heI
      4 40 1 5 1 lm6HiB11_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6HiB11_ev4_52 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
