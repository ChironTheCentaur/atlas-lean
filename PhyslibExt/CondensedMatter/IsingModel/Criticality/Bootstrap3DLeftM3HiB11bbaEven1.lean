/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11bbaCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5090, 0.5120] x [1.134375, 1.142187]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm3HiB11bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB11bba_ev2_0 :
    lm3HiB11bba_evBoxOk 2 ⟨96, 97, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_1 :
    lm3HiB11bba_evBoxOk 2 ⟨97, 99, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_2 :
    lm3HiB11bba_evBoxOk 2 ⟨99, 101, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_3 :
    lm3HiB11bba_evBoxOk 2 ⟨101, 103, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_4 :
    lm3HiB11bba_evBoxOk 2 ⟨103, 105, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_5 :
    lm3HiB11bba_evBoxOk 2 ⟨105, 107, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_6 :
    lm3HiB11bba_evBoxOk 2 ⟨107, 109, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_7 :
    lm3HiB11bba_evBoxOk 2 ⟨109, 113, 32, 15, 6, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_8 :
    lm3HiB11bba_evBoxOk 2 ⟨113, 117, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_9 :
    lm3HiB11bba_evBoxOk 2 ⟨117, 121, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_10 :
    lm3HiB11bba_evBoxOk 2 ⟨121, 125, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_11 :
    lm3HiB11bba_evBoxOk 2 ⟨125, 129, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_12 :
    lm3HiB11bba_evBoxOk 2 ⟨129, 133, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_13 :
    lm3HiB11bba_evBoxOk 2 ⟨133, 137, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_14 :
    lm3HiB11bba_evBoxOk 2 ⟨137, 141, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_15 :
    lm3HiB11bba_evBoxOk 2 ⟨141, 145, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_16 :
    lm3HiB11bba_evBoxOk 2 ⟨145, 149, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_17 :
    lm3HiB11bba_evBoxOk 2 ⟨149, 153, 32, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_18 :
    lm3HiB11bba_evBoxOk 2 ⟨153, 157, 32, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_19 :
    lm3HiB11bba_evBoxOk 2 ⟨157, 159, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_20 :
    lm3HiB11bba_evBoxOk 2 ⟨159, 161, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_21 :
    lm3HiB11bba_evBoxOk 2 ⟨161, 163, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_22 :
    lm3HiB11bba_evBoxOk 2 ⟨163, 165, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_23 :
    lm3HiB11bba_evBoxOk 2 ⟨165, 167, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_24 :
    lm3HiB11bba_evBoxOk 2 ⟨167, 169, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_25 :
    lm3HiB11bba_evBoxOk 2 ⟨169, 171, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_26 :
    lm3HiB11bba_evBoxOk 2 ⟨171, 173, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_27 :
    lm3HiB11bba_evBoxOk 2 ⟨173, 175, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_28 :
    lm3HiB11bba_evBoxOk 2 ⟨175, 177, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_29 :
    lm3HiB11bba_evBoxOk 2 ⟨177, 181, 32, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_30 :
    lm3HiB11bba_evBoxOk 2 ⟨181, 185, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_31 :
    lm3HiB11bba_evBoxOk 2 ⟨185, 189, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_32 :
    lm3HiB11bba_evBoxOk 2 ⟨189, 193, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_33 :
    lm3HiB11bba_evBoxOk 2 ⟨193, 197, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_34 :
    lm3HiB11bba_evBoxOk 2 ⟨197, 201, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_35 :
    lm3HiB11bba_evBoxOk 2 ⟨201, 205, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_36 :
    lm3HiB11bba_evBoxOk 2 ⟨205, 213, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_37 :
    lm3HiB11bba_evBoxOk 2 ⟨213, 221, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_38 :
    lm3HiB11bba_evBoxOk 2 ⟨221, 229, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_39 :
    lm3HiB11bba_evBoxOk 2 ⟨229, 237, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_40 :
    lm3HiB11bba_evBoxOk 2 ⟨237, 245, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_41 :
    lm3HiB11bba_evBoxOk 2 ⟨245, 253, 32, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_42 :
    lm3HiB11bba_evBoxOk 2 ⟨253, 261, 32, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_43 :
    lm3HiB11bba_evBoxOk 2 ⟨261, 277, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_44 :
    lm3HiB11bba_evBoxOk 2 ⟨277, 293, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_45 :
    lm3HiB11bba_evBoxOk 2 ⟨293, 309, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_46 :
    lm3HiB11bba_evBoxOk 2 ⟨309, 325, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_47 :
    lm3HiB11bba_evBoxOk 2 ⟨325, 341, 32, 11, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_48 :
    lm3HiB11bba_evBoxOk 2 ⟨341, 357, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_49 :
    lm3HiB11bba_evBoxOk 2 ⟨357, 373, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_50 :
    lm3HiB11bba_evBoxOk 2 ⟨373, 405, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_51 :
    lm3HiB11bba_evBoxOk 2 ⟨405, 437, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_52 :
    lm3HiB11bba_evBoxOk 2 ⟨437, 469, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_53 :
    lm3HiB11bba_evBoxOk 2 ⟨469, 501, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_54 :
    lm3HiB11bba_evBoxOk 2 ⟨501, 533, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_55 :
    lm3HiB11bba_evBoxOk 2 ⟨533, 565, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_56 :
    lm3HiB11bba_evBoxOk 2 ⟨565, 597, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_57 :
    lm3HiB11bba_evBoxOk 2 ⟨597, 629, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_58 :
    lm3HiB11bba_evBoxOk 2 ⟨629, 693, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_59 :
    lm3HiB11bba_evBoxOk 2 ⟨693, 757, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_60 :
    lm3HiB11bba_evBoxOk 2 ⟨757, 821, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_61 :
    lm3HiB11bba_evBoxOk 2 ⟨821, 885, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_62 :
    lm3HiB11bba_evBoxOk 2 ⟨885, 949, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiB11bba_ev2_63 :
    lm3HiB11bba_evBoxOk 2 ⟨949, 1024, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem lm3HiB11bba_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11bba_m11 lm3HiB11bba_m12 lm3HiB11bba_m22
      lm3HiB11bba_m11Col lm3HiB11bba_m12Col lm3HiB11bba_m22Col
      lm3HiB11bba_hsI lm3HiB11bba_hσI lm3HiB11bba_heI
      2 32 1 3 1 lm3HiB11bba_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiB11bba_ev2_63 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
