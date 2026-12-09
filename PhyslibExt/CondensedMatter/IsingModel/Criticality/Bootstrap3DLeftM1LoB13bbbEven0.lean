/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoB13bbbCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5045, 0.5060] x [0.8875, 0.9000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `lm1LoB13bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1LoB13bbb_ev0_0 :
    lm1LoB13bbb_evBoxOk 0 ⟨192, 193, 64, 9, 6, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_1 :
    lm1LoB13bbb_evBoxOk 0 ⟨193, 195, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_2 :
    lm1LoB13bbb_evBoxOk 0 ⟨195, 199, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_3 :
    lm1LoB13bbb_evBoxOk 0 ⟨199, 207, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_4 :
    lm1LoB13bbb_evBoxOk 0 ⟨207, 215, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_5 :
    lm1LoB13bbb_evBoxOk 0 ⟨215, 231, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_6 :
    lm1LoB13bbb_evBoxOk 0 ⟨231, 247, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_7 :
    lm1LoB13bbb_evBoxOk 0 ⟨247, 263, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_8 :
    lm1LoB13bbb_evBoxOk 0 ⟨263, 279, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_9 :
    lm1LoB13bbb_evBoxOk 0 ⟨279, 295, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_10 :
    lm1LoB13bbb_evBoxOk 0 ⟨295, 311, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_11 :
    lm1LoB13bbb_evBoxOk 0 ⟨311, 327, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_12 :
    lm1LoB13bbb_evBoxOk 0 ⟨327, 343, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_13 :
    lm1LoB13bbb_evBoxOk 0 ⟨343, 359, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_14 :
    lm1LoB13bbb_evBoxOk 0 ⟨359, 375, 64, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_15 :
    lm1LoB13bbb_evBoxOk 0 ⟨375, 391, 64, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_16 :
    lm1LoB13bbb_evBoxOk 0 ⟨391, 423, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_17 :
    lm1LoB13bbb_evBoxOk 0 ⟨423, 455, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_18 :
    lm1LoB13bbb_evBoxOk 0 ⟨455, 487, 64, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_19 :
    lm1LoB13bbb_evBoxOk 0 ⟨487, 519, 64, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_20 :
    lm1LoB13bbb_evBoxOk 0 ⟨519, 551, 64, 6, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_21 :
    lm1LoB13bbb_evBoxOk 0 ⟨551, 583, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_22 :
    lm1LoB13bbb_evBoxOk 0 ⟨583, 647, 64, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_23 :
    lm1LoB13bbb_evBoxOk 0 ⟨647, 711, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_24 :
    lm1LoB13bbb_evBoxOk 0 ⟨711, 775, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_25 :
    lm1LoB13bbb_evBoxOk 0 ⟨775, 839, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_26 :
    lm1LoB13bbb_evBoxOk 0 ⟨839, 903, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_27 :
    lm1LoB13bbb_evBoxOk 0 ⟨903, 967, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_28 :
    lm1LoB13bbb_evBoxOk 0 ⟨967, 1095, 64, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_29 :
    lm1LoB13bbb_evBoxOk 0 ⟨2190, 2375, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm1LoB13bbb_ev0_30 :
    lm1LoB13bbb_evBoxOk 0 ⟨2375, 2560, 128, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm1LoB13bbb_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1LoB13bbb_m11 lm1LoB13bbb_m12 lm1LoB13bbb_m22
      lm1LoB13bbb_m11Col lm1LoB13bbb_m12Col lm1LoB13bbb_m22Col
      lm1LoB13bbb_hsI lm1LoB13bbb_hσI lm1LoB13bbb_heI
      0 20 1 3 1 lm1LoB13bbb_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1LoB13bbb_ev0_30 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
