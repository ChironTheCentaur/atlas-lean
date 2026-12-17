/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11bbbaCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5090, 0.5105] x [1.142187, 1.150000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm3HiB11bbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB11bbba_ev4_0 :
    lm3HiB11bbba_evBoxOk 4 ⟨160, 161, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_1 :
    lm3HiB11bbba_evBoxOk 4 ⟨161, 163, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_2 :
    lm3HiB11bbba_evBoxOk 4 ⟨163, 165, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_3 :
    lm3HiB11bbba_evBoxOk 4 ⟨165, 167, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_4 :
    lm3HiB11bbba_evBoxOk 4 ⟨167, 169, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_5 :
    lm3HiB11bbba_evBoxOk 4 ⟨169, 171, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_6 :
    lm3HiB11bbba_evBoxOk 4 ⟨171, 173, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_7 :
    lm3HiB11bbba_evBoxOk 4 ⟨173, 175, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_8 :
    lm3HiB11bbba_evBoxOk 4 ⟨175, 177, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_9 :
    lm3HiB11bbba_evBoxOk 4 ⟨177, 179, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_10 :
    lm3HiB11bbba_evBoxOk 4 ⟨179, 181, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_11 :
    lm3HiB11bbba_evBoxOk 4 ⟨181, 183, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_12 :
    lm3HiB11bbba_evBoxOk 4 ⟨183, 185, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_13 :
    lm3HiB11bbba_evBoxOk 4 ⟨185, 187, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_14 :
    lm3HiB11bbba_evBoxOk 4 ⟨187, 189, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_15 :
    lm3HiB11bbba_evBoxOk 4 ⟨189, 193, 32, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_16 :
    lm3HiB11bbba_evBoxOk 4 ⟨193, 197, 32, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_17 :
    lm3HiB11bbba_evBoxOk 4 ⟨197, 201, 32, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_18 :
    lm3HiB11bbba_evBoxOk 4 ⟨201, 203, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_19 :
    lm3HiB11bbba_evBoxOk 4 ⟨203, 205, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_20 :
    lm3HiB11bbba_evBoxOk 4 ⟨205, 207, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_21 :
    lm3HiB11bbba_evBoxOk 4 ⟨207, 209, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_22 :
    lm3HiB11bbba_evBoxOk 4 ⟨209, 211, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_23 :
    lm3HiB11bbba_evBoxOk 4 ⟨211, 213, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_24 :
    lm3HiB11bbba_evBoxOk 4 ⟨213, 215, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_25 :
    lm3HiB11bbba_evBoxOk 4 ⟨215, 217, 32, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_26 :
    lm3HiB11bbba_evBoxOk 4 ⟨217, 219, 32, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_27 :
    lm3HiB11bbba_evBoxOk 4 ⟨219, 221, 32, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_28 :
    lm3HiB11bbba_evBoxOk 4 ⟨221, 223, 32, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_29 :
    lm3HiB11bbba_evBoxOk 4 ⟨223, 225, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_30 :
    lm3HiB11bbba_evBoxOk 4 ⟨225, 227, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_31 :
    lm3HiB11bbba_evBoxOk 4 ⟨227, 229, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_32 :
    lm3HiB11bbba_evBoxOk 4 ⟨229, 231, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_33 :
    lm3HiB11bbba_evBoxOk 4 ⟨231, 233, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_34 :
    lm3HiB11bbba_evBoxOk 4 ⟨233, 237, 32, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_35 :
    lm3HiB11bbba_evBoxOk 4 ⟨237, 241, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_36 :
    lm3HiB11bbba_evBoxOk 4 ⟨241, 245, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_37 :
    lm3HiB11bbba_evBoxOk 4 ⟨245, 249, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_38 :
    lm3HiB11bbba_evBoxOk 4 ⟨249, 253, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_39 :
    lm3HiB11bbba_evBoxOk 4 ⟨253, 261, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_40 :
    lm3HiB11bbba_evBoxOk 4 ⟨261, 269, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_41 :
    lm3HiB11bbba_evBoxOk 4 ⟨269, 277, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_42 :
    lm3HiB11bbba_evBoxOk 4 ⟨277, 285, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_43 :
    lm3HiB11bbba_evBoxOk 4 ⟨285, 293, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_44 :
    lm3HiB11bbba_evBoxOk 4 ⟨293, 301, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_45 :
    lm3HiB11bbba_evBoxOk 4 ⟨301, 317, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_46 :
    lm3HiB11bbba_evBoxOk 4 ⟨317, 333, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_47 :
    lm3HiB11bbba_evBoxOk 4 ⟨333, 349, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_48 :
    lm3HiB11bbba_evBoxOk 4 ⟨349, 365, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_49 :
    lm3HiB11bbba_evBoxOk 4 ⟨365, 381, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_50 :
    lm3HiB11bbba_evBoxOk 4 ⟨381, 397, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_51 :
    lm3HiB11bbba_evBoxOk 4 ⟨397, 413, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_52 :
    lm3HiB11bbba_evBoxOk 4 ⟨413, 445, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_53 :
    lm3HiB11bbba_evBoxOk 4 ⟨445, 477, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_54 :
    lm3HiB11bbba_evBoxOk 4 ⟨477, 509, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_55 :
    lm3HiB11bbba_evBoxOk 4 ⟨509, 541, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_56 :
    lm3HiB11bbba_evBoxOk 4 ⟨541, 573, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_57 :
    lm3HiB11bbba_evBoxOk 4 ⟨573, 605, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_58 :
    lm3HiB11bbba_evBoxOk 4 ⟨605, 637, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_59 :
    lm3HiB11bbba_evBoxOk 4 ⟨637, 701, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_60 :
    lm3HiB11bbba_evBoxOk 4 ⟨701, 765, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_61 :
    lm3HiB11bbba_evBoxOk 4 ⟨765, 829, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_62 :
    lm3HiB11bbba_evBoxOk 4 ⟨829, 893, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_63 :
    lm3HiB11bbba_evBoxOk 4 ⟨893, 957, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bbba_ev4_64 :
    lm3HiB11bbba_evBoxOk 4 ⟨957, 1024, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiB11bbba_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bbba_m11 lm3HiB11bbba_m12 lm3HiB11bbba_m22
      lm3HiB11bbba_m11Col lm3HiB11bbba_m12Col lm3HiB11bbba_m22Col
      lm3HiB11bbba_hsI lm3HiB11bbba_hσI lm3HiB11bbba_heI
      4 32 1 5 1 lm3HiB11bbba_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bbba_ev4_64 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
