/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB12Core

/-!
# Mixed Even Continuum Chunk 1 for `[0.5090, 0.5120] x [0.8000, 0.8500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..4]` for `lm3LoB12` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB12_ev2_0 :
    lm3LoB12_evBoxOk 2 ⟨96, 97, 32, 9, 5, 2⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_1 :
    lm3LoB12_evBoxOk 2 ⟨97, 99, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_2 :
    lm3LoB12_evBoxOk 2 ⟨99, 103, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_3 :
    lm3LoB12_evBoxOk 2 ⟨103, 107, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_4 :
    lm3LoB12_evBoxOk 2 ⟨107, 111, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_5 :
    lm3LoB12_evBoxOk 2 ⟨111, 115, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_6 :
    lm3LoB12_evBoxOk 2 ⟨115, 123, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_7 :
    lm3LoB12_evBoxOk 2 ⟨123, 131, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_8 :
    lm3LoB12_evBoxOk 2 ⟨131, 139, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_9 :
    lm3LoB12_evBoxOk 2 ⟨139, 147, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_10 :
    lm3LoB12_evBoxOk 2 ⟨147, 155, 32, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_11 :
    lm3LoB12_evBoxOk 2 ⟨155, 159, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_12 :
    lm3LoB12_evBoxOk 2 ⟨159, 163, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_13 :
    lm3LoB12_evBoxOk 2 ⟨163, 167, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_14 :
    lm3LoB12_evBoxOk 2 ⟨167, 171, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_15 :
    lm3LoB12_evBoxOk 2 ⟨171, 175, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_16 :
    lm3LoB12_evBoxOk 2 ⟨175, 183, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_17 :
    lm3LoB12_evBoxOk 2 ⟨183, 191, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_18 :
    lm3LoB12_evBoxOk 2 ⟨191, 199, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_19 :
    lm3LoB12_evBoxOk 2 ⟨199, 207, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_20 :
    lm3LoB12_evBoxOk 2 ⟨207, 215, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_21 :
    lm3LoB12_evBoxOk 2 ⟨215, 231, 32, 7, 5, 2⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_22 :
    lm3LoB12_evBoxOk 2 ⟨231, 247, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_23 :
    lm3LoB12_evBoxOk 2 ⟨247, 263, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_24 :
    lm3LoB12_evBoxOk 2 ⟨263, 279, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_25 :
    lm3LoB12_evBoxOk 2 ⟨279, 295, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_26 :
    lm3LoB12_evBoxOk 2 ⟨295, 311, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_27 :
    lm3LoB12_evBoxOk 2 ⟨311, 327, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_28 :
    lm3LoB12_evBoxOk 2 ⟨327, 343, 32, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_29 :
    lm3LoB12_evBoxOk 2 ⟨343, 359, 32, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_30 :
    lm3LoB12_evBoxOk 2 ⟨359, 391, 32, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_31 :
    lm3LoB12_evBoxOk 2 ⟨391, 423, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_32 :
    lm3LoB12_evBoxOk 2 ⟨423, 455, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_33 :
    lm3LoB12_evBoxOk 2 ⟨455, 487, 32, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_34 :
    lm3LoB12_evBoxOk 2 ⟨487, 519, 32, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_35 :
    lm3LoB12_evBoxOk 2 ⟨519, 551, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_36 :
    lm3LoB12_evBoxOk 2 ⟨551, 583, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_37 :
    lm3LoB12_evBoxOk 2 ⟨1166, 1223, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev2_38 :
    lm3LoB12_evBoxOk 2 ⟨1223, 1280, 64, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB12_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB12_m11 lm3LoB12_m12 lm3LoB12_m22
      lm3LoB12_m11Col lm3LoB12_m12Col lm3LoB12_m22Col
      lm3LoB12_hsI lm3LoB12_hσI lm3LoB12_heI
      2 20 1 3 1 lm3LoB12_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev2_38 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB12_ev4_0 :
    lm3LoB12_evBoxOk 4 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_1 :
    lm3LoB12_evBoxOk 4 ⟨21, 22, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_2 :
    lm3LoB12_evBoxOk 4 ⟨22, 23, 4, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_3 :
    lm3LoB12_evBoxOk 4 ⟨23, 24, 4, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_4 :
    lm3LoB12_evBoxOk 4 ⟨24, 25, 4, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_5 :
    lm3LoB12_evBoxOk 4 ⟨25, 26, 4, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_6 :
    lm3LoB12_evBoxOk 4 ⟨26, 27, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_7 :
    lm3LoB12_evBoxOk 4 ⟨27, 28, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_8 :
    lm3LoB12_evBoxOk 4 ⟨28, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_9 :
    lm3LoB12_evBoxOk 4 ⟨29, 30, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_10 :
    lm3LoB12_evBoxOk 4 ⟨30, 31, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_11 :
    lm3LoB12_evBoxOk 4 ⟨31, 33, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_12 :
    lm3LoB12_evBoxOk 4 ⟨33, 35, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_13 :
    lm3LoB12_evBoxOk 4 ⟨35, 37, 4, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_14 :
    lm3LoB12_evBoxOk 4 ⟨37, 39, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_15 :
    lm3LoB12_evBoxOk 4 ⟨39, 41, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_16 :
    lm3LoB12_evBoxOk 4 ⟨41, 43, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_17 :
    lm3LoB12_evBoxOk 4 ⟨43, 45, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_18 :
    lm3LoB12_evBoxOk 4 ⟨45, 47, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_19 :
    lm3LoB12_evBoxOk 4 ⟨47, 51, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_20 :
    lm3LoB12_evBoxOk 4 ⟨51, 55, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_21 :
    lm3LoB12_evBoxOk 4 ⟨55, 59, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_22 :
    lm3LoB12_evBoxOk 4 ⟨59, 63, 4, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_23 :
    lm3LoB12_evBoxOk 4 ⟨63, 67, 4, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_24 :
    lm3LoB12_evBoxOk 4 ⟨67, 71, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_25 :
    lm3LoB12_evBoxOk 4 ⟨71, 75, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB12_ev4_26 :
    lm3LoB12_evBoxOk 4 ⟨75, 80, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB12_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB12_m11 lm3LoB12_m12 lm3LoB12_m22
      lm3LoB12_m11Col lm3LoB12_m12Col lm3LoB12_m22Col
      lm3LoB12_hsI lm3LoB12_hσI lm3LoB12_heI
      4 20 1 5 1 lm3LoB12_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB12_ev4_26 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
