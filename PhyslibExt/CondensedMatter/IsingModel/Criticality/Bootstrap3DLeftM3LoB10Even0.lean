/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB10Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5090, 0.5120] x [0.7000, 0.7500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..2]` for `lm3LoB10` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB10_ev0_0 :
    lm3LoB10_evBoxOk 0 ⟨24, 25, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_1 :
    lm3LoB10_evBoxOk 0 ⟨25, 27, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_2 :
    lm3LoB10_evBoxOk 0 ⟨27, 29, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_3 :
    lm3LoB10_evBoxOk 0 ⟨29, 31, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_4 :
    lm3LoB10_evBoxOk 0 ⟨31, 33, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_5 :
    lm3LoB10_evBoxOk 0 ⟨33, 35, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_6 :
    lm3LoB10_evBoxOk 0 ⟨35, 37, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_7 :
    lm3LoB10_evBoxOk 0 ⟨37, 39, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_8 :
    lm3LoB10_evBoxOk 0 ⟨39, 41, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_9 :
    lm3LoB10_evBoxOk 0 ⟨41, 43, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_10 :
    lm3LoB10_evBoxOk 0 ⟨43, 45, 8, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_11 :
    lm3LoB10_evBoxOk 0 ⟨45, 49, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_12 :
    lm3LoB10_evBoxOk 0 ⟨49, 53, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_13 :
    lm3LoB10_evBoxOk 0 ⟨53, 57, 8, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_14 :
    lm3LoB10_evBoxOk 0 ⟨57, 61, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_15 :
    lm3LoB10_evBoxOk 0 ⟨61, 65, 8, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_16 :
    lm3LoB10_evBoxOk 0 ⟨65, 69, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_17 :
    lm3LoB10_evBoxOk 0 ⟨69, 73, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_18 :
    lm3LoB10_evBoxOk 0 ⟨73, 77, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_19 :
    lm3LoB10_evBoxOk 0 ⟨77, 81, 8, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_20 :
    lm3LoB10_evBoxOk 0 ⟨81, 85, 8, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_21 :
    lm3LoB10_evBoxOk 0 ⟨85, 93, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_22 :
    lm3LoB10_evBoxOk 0 ⟨93, 101, 8, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_23 :
    lm3LoB10_evBoxOk 0 ⟨101, 109, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_24 :
    lm3LoB10_evBoxOk 0 ⟨109, 117, 8, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_25 :
    lm3LoB10_evBoxOk 0 ⟨117, 125, 8, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_26 :
    lm3LoB10_evBoxOk 0 ⟨125, 133, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_27 :
    lm3LoB10_evBoxOk 0 ⟨133, 141, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_28 :
    lm3LoB10_evBoxOk 0 ⟨141, 149, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev0_29 :
    lm3LoB10_evBoxOk 0 ⟨149, 160, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB10_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB10_m11 lm3LoB10_m12 lm3LoB10_m22
      lm3LoB10_m11Col lm3LoB10_m12Col lm3LoB10_m22Col
      lm3LoB10_hsI lm3LoB10_hσI lm3LoB10_heI
      0 20 1 3 1 lm3LoB10_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev0_29 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm3LoB10_ev2_0 :
    lm3LoB10_evBoxOk 2 ⟨96, 97, 32, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_1 :
    lm3LoB10_evBoxOk 2 ⟨97, 99, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_2 :
    lm3LoB10_evBoxOk 2 ⟨99, 103, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_3 :
    lm3LoB10_evBoxOk 2 ⟨103, 107, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_4 :
    lm3LoB10_evBoxOk 2 ⟨107, 115, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_5 :
    lm3LoB10_evBoxOk 2 ⟨115, 123, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_6 :
    lm3LoB10_evBoxOk 2 ⟨123, 131, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_7 :
    lm3LoB10_evBoxOk 2 ⟨131, 139, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_8 :
    lm3LoB10_evBoxOk 2 ⟨139, 147, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_9 :
    lm3LoB10_evBoxOk 2 ⟨147, 155, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_10 :
    lm3LoB10_evBoxOk 2 ⟨155, 163, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_11 :
    lm3LoB10_evBoxOk 2 ⟨163, 171, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_12 :
    lm3LoB10_evBoxOk 2 ⟨171, 179, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_13 :
    lm3LoB10_evBoxOk 2 ⟨179, 187, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_14 :
    lm3LoB10_evBoxOk 2 ⟨187, 195, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_15 :
    lm3LoB10_evBoxOk 2 ⟨195, 203, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_16 :
    lm3LoB10_evBoxOk 2 ⟨203, 219, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_17 :
    lm3LoB10_evBoxOk 2 ⟨219, 235, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_18 :
    lm3LoB10_evBoxOk 2 ⟨235, 251, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_19 :
    lm3LoB10_evBoxOk 2 ⟨251, 267, 32, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_20 :
    lm3LoB10_evBoxOk 2 ⟨267, 283, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_21 :
    lm3LoB10_evBoxOk 2 ⟨283, 299, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_22 :
    lm3LoB10_evBoxOk 2 ⟨299, 315, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_23 :
    lm3LoB10_evBoxOk 2 ⟨315, 331, 32, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_24 :
    lm3LoB10_evBoxOk 2 ⟨331, 347, 32, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_25 :
    lm3LoB10_evBoxOk 2 ⟨347, 379, 32, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_26 :
    lm3LoB10_evBoxOk 2 ⟨379, 411, 32, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_27 :
    lm3LoB10_evBoxOk 2 ⟨411, 443, 32, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_28 :
    lm3LoB10_evBoxOk 2 ⟨443, 475, 32, 4, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_29 :
    lm3LoB10_evBoxOk 2 ⟨475, 507, 32, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_30 :
    lm3LoB10_evBoxOk 2 ⟨507, 539, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_31 :
    lm3LoB10_evBoxOk 2 ⟨539, 571, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_32 :
    lm3LoB10_evBoxOk 2 ⟨571, 603, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB10_ev2_33 :
    lm3LoB10_evBoxOk 2 ⟨603, 640, 32, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB10_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB10_m11 lm3LoB10_m12 lm3LoB10_m22
      lm3LoB10_m11Col lm3LoB10_m12Col lm3LoB10_m22Col
      lm3LoB10_hsI lm3LoB10_hσI lm3LoB10_heI
      2 20 1 3 1 lm3LoB10_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB10_ev2_33 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
