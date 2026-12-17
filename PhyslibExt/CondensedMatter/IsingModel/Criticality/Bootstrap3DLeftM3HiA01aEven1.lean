/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA01aCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5060, 0.5090] x [0.9625, 0.9938]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm3HiA01a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiA01a_ev2_0 :
    lm3HiA01a_evBoxOk 2 ⟨48, 49, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_1 :
    lm3HiA01a_evBoxOk 2 ⟨49, 51, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_2 :
    lm3HiA01a_evBoxOk 2 ⟨51, 53, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_3 :
    lm3HiA01a_evBoxOk 2 ⟨53, 55, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_4 :
    lm3HiA01a_evBoxOk 2 ⟨55, 57, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_5 :
    lm3HiA01a_evBoxOk 2 ⟨57, 59, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_6 :
    lm3HiA01a_evBoxOk 2 ⟨59, 61, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_7 :
    lm3HiA01a_evBoxOk 2 ⟨61, 63, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_8 :
    lm3HiA01a_evBoxOk 2 ⟨63, 67, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_9 :
    lm3HiA01a_evBoxOk 2 ⟨67, 71, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_10 :
    lm3HiA01a_evBoxOk 2 ⟨71, 73, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_11 :
    lm3HiA01a_evBoxOk 2 ⟨73, 75, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_12 :
    lm3HiA01a_evBoxOk 2 ⟨75, 77, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_13 :
    lm3HiA01a_evBoxOk 2 ⟨77, 79, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_14 :
    lm3HiA01a_evBoxOk 2 ⟨79, 81, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_15 :
    lm3HiA01a_evBoxOk 2 ⟨81, 83, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_16 :
    lm3HiA01a_evBoxOk 2 ⟨83, 85, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_17 :
    lm3HiA01a_evBoxOk 2 ⟨85, 87, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_18 :
    lm3HiA01a_evBoxOk 2 ⟨87, 89, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_19 :
    lm3HiA01a_evBoxOk 2 ⟨89, 91, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_20 :
    lm3HiA01a_evBoxOk 2 ⟨91, 93, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_21 :
    lm3HiA01a_evBoxOk 2 ⟨93, 95, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_22 :
    lm3HiA01a_evBoxOk 2 ⟨95, 97, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_23 :
    lm3HiA01a_evBoxOk 2 ⟨97, 101, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_24 :
    lm3HiA01a_evBoxOk 2 ⟨101, 105, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_25 :
    lm3HiA01a_evBoxOk 2 ⟨105, 109, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_26 :
    lm3HiA01a_evBoxOk 2 ⟨109, 113, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_27 :
    lm3HiA01a_evBoxOk 2 ⟨113, 117, 16, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_28 :
    lm3HiA01a_evBoxOk 2 ⟨117, 125, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_29 :
    lm3HiA01a_evBoxOk 2 ⟨125, 133, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_30 :
    lm3HiA01a_evBoxOk 2 ⟨133, 141, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_31 :
    lm3HiA01a_evBoxOk 2 ⟨141, 149, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_32 :
    lm3HiA01a_evBoxOk 2 ⟨149, 157, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_33 :
    lm3HiA01a_evBoxOk 2 ⟨157, 173, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_34 :
    lm3HiA01a_evBoxOk 2 ⟨173, 189, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_35 :
    lm3HiA01a_evBoxOk 2 ⟨189, 205, 16, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_36 :
    lm3HiA01a_evBoxOk 2 ⟨205, 221, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_37 :
    lm3HiA01a_evBoxOk 2 ⟨221, 237, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_38 :
    lm3HiA01a_evBoxOk 2 ⟨237, 253, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_39 :
    lm3HiA01a_evBoxOk 2 ⟨253, 285, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_40 :
    lm3HiA01a_evBoxOk 2 ⟨285, 317, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_41 :
    lm3HiA01a_evBoxOk 2 ⟨317, 349, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_42 :
    lm3HiA01a_evBoxOk 2 ⟨349, 381, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_43 :
    lm3HiA01a_evBoxOk 2 ⟨381, 413, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_44 :
    lm3HiA01a_evBoxOk 2 ⟨413, 445, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_45 :
    lm3HiA01a_evBoxOk 2 ⟨445, 509, 16, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem lm3HiA01a_ev2_46 :
    lm3HiA01a_evBoxOk 2 ⟨509, 576, 16, 3, 3, 0⟩ = true := by
  decide +kernel
theorem lm3HiA01a_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA01a_m11 lm3HiA01a_m12 lm3HiA01a_m22
      lm3HiA01a_m11Col lm3HiA01a_m12Col lm3HiA01a_m22Col
      lm3HiA01a_hsI lm3HiA01a_hσI lm3HiA01a_heI
      2 36 1 3 1 lm3HiA01a_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3HiA01a_ev2_46 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
