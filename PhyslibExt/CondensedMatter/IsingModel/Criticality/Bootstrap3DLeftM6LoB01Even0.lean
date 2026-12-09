/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB01Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5120, 0.5145] x [0.7500, 0.8000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..2]` for `lm6LoB01` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoB01_ev0_0 :
    lm6LoB01_evBoxOk 0 ⟨24, 25, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_1 :
    lm6LoB01_evBoxOk 0 ⟨25, 26, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_2 :
    lm6LoB01_evBoxOk 0 ⟨13, 14, 4, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_3 :
    lm6LoB01_evBoxOk 0 ⟨14, 15, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_4 :
    lm6LoB01_evBoxOk 0 ⟨15, 16, 4, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_5 :
    lm6LoB01_evBoxOk 0 ⟨16, 17, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_6 :
    lm6LoB01_evBoxOk 0 ⟨17, 18, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_7 :
    lm6LoB01_evBoxOk 0 ⟨18, 19, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_8 :
    lm6LoB01_evBoxOk 0 ⟨19, 20, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_9 :
    lm6LoB01_evBoxOk 0 ⟨20, 21, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_10 :
    lm6LoB01_evBoxOk 0 ⟨21, 22, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_11 :
    lm6LoB01_evBoxOk 0 ⟨22, 23, 4, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_12 :
    lm6LoB01_evBoxOk 0 ⟨23, 25, 4, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_13 :
    lm6LoB01_evBoxOk 0 ⟨25, 27, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_14 :
    lm6LoB01_evBoxOk 0 ⟨27, 29, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_15 :
    lm6LoB01_evBoxOk 0 ⟨29, 31, 4, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_16 :
    lm6LoB01_evBoxOk 0 ⟨31, 33, 4, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_17 :
    lm6LoB01_evBoxOk 0 ⟨33, 35, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_18 :
    lm6LoB01_evBoxOk 0 ⟨35, 37, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_19 :
    lm6LoB01_evBoxOk 0 ⟨37, 39, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_20 :
    lm6LoB01_evBoxOk 0 ⟨39, 41, 4, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_21 :
    lm6LoB01_evBoxOk 0 ⟨41, 43, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_22 :
    lm6LoB01_evBoxOk 0 ⟨43, 45, 4, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_23 :
    lm6LoB01_evBoxOk 0 ⟨45, 49, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_24 :
    lm6LoB01_evBoxOk 0 ⟨49, 53, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_25 :
    lm6LoB01_evBoxOk 0 ⟨53, 57, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_26 :
    lm6LoB01_evBoxOk 0 ⟨57, 61, 4, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_27 :
    lm6LoB01_evBoxOk 0 ⟨61, 65, 4, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_28 :
    lm6LoB01_evBoxOk 0 ⟨65, 69, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_29 :
    lm6LoB01_evBoxOk 0 ⟨69, 73, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_30 :
    lm6LoB01_evBoxOk 0 ⟨146, 153, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev0_31 :
    lm6LoB01_evBoxOk 0 ⟨153, 160, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6LoB01_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB01_m11 lm6LoB01_m12 lm6LoB01_m22
      lm6LoB01_m11Col lm6LoB01_m12Col lm6LoB01_m22Col
      lm6LoB01_hsI lm6LoB01_hσI lm6LoB01_heI
      0 20 1 3 1 lm6LoB01_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev0_31 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem lm6LoB01_ev2_0 :
    lm6LoB01_evBoxOk 2 ⟨48, 49, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_1 :
    lm6LoB01_evBoxOk 2 ⟨49, 51, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_2 :
    lm6LoB01_evBoxOk 2 ⟨51, 53, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_3 :
    lm6LoB01_evBoxOk 2 ⟨53, 55, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_4 :
    lm6LoB01_evBoxOk 2 ⟨55, 59, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_5 :
    lm6LoB01_evBoxOk 2 ⟨59, 63, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_6 :
    lm6LoB01_evBoxOk 2 ⟨63, 67, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_7 :
    lm6LoB01_evBoxOk 2 ⟨67, 71, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_8 :
    lm6LoB01_evBoxOk 2 ⟨71, 75, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_9 :
    lm6LoB01_evBoxOk 2 ⟨75, 79, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_10 :
    lm6LoB01_evBoxOk 2 ⟨79, 83, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_11 :
    lm6LoB01_evBoxOk 2 ⟨83, 87, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_12 :
    lm6LoB01_evBoxOk 2 ⟨87, 91, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_13 :
    lm6LoB01_evBoxOk 2 ⟨91, 95, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_14 :
    lm6LoB01_evBoxOk 2 ⟨95, 99, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_15 :
    lm6LoB01_evBoxOk 2 ⟨99, 103, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_16 :
    lm6LoB01_evBoxOk 2 ⟨103, 107, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_17 :
    lm6LoB01_evBoxOk 2 ⟨107, 115, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_18 :
    lm6LoB01_evBoxOk 2 ⟨115, 123, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_19 :
    lm6LoB01_evBoxOk 2 ⟨123, 131, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_20 :
    lm6LoB01_evBoxOk 2 ⟨131, 139, 16, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_21 :
    lm6LoB01_evBoxOk 2 ⟨139, 147, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_22 :
    lm6LoB01_evBoxOk 2 ⟨147, 155, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_23 :
    lm6LoB01_evBoxOk 2 ⟨155, 163, 16, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_24 :
    lm6LoB01_evBoxOk 2 ⟨163, 171, 16, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_25 :
    lm6LoB01_evBoxOk 2 ⟨171, 179, 16, 5, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_26 :
    lm6LoB01_evBoxOk 2 ⟨179, 195, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_27 :
    lm6LoB01_evBoxOk 2 ⟨195, 211, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_28 :
    lm6LoB01_evBoxOk 2 ⟨211, 227, 16, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_29 :
    lm6LoB01_evBoxOk 2 ⟨227, 243, 16, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_30 :
    lm6LoB01_evBoxOk 2 ⟨243, 259, 16, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_31 :
    lm6LoB01_evBoxOk 2 ⟨259, 275, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_32 :
    lm6LoB01_evBoxOk 2 ⟨275, 291, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_33 :
    lm6LoB01_evBoxOk 2 ⟨582, 611, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm6LoB01_ev2_34 :
    lm6LoB01_evBoxOk 2 ⟨611, 640, 32, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm6LoB01_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB01_m11 lm6LoB01_m12 lm6LoB01_m22
      lm6LoB01_m11Col lm6LoB01_m12Col lm6LoB01_m22Col
      lm6LoB01_hsI lm6LoB01_hσI lm6LoB01_heI
      2 20 1 3 1 lm6LoB01_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm6LoB01_ev2_34 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
