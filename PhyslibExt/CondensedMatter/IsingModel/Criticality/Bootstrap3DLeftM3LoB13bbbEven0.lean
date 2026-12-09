/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13bbbCore

/-!
# Mixed Even Continuum Chunk 0 for `[0.5090, 0.5120] x [0.8938, 0.9000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `lm3LoB13bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB13bbb_ev0_0 :
    lm3LoB13bbb_evBoxOk 0 ⟨192, 193, 64, 11, 6, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_1 :
    lm3LoB13bbb_evBoxOk 0 ⟨193, 195, 64, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_2 :
    lm3LoB13bbb_evBoxOk 0 ⟨195, 199, 64, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_3 :
    lm3LoB13bbb_evBoxOk 0 ⟨199, 207, 64, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_4 :
    lm3LoB13bbb_evBoxOk 0 ⟨207, 215, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_5 :
    lm3LoB13bbb_evBoxOk 0 ⟨215, 231, 64, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_6 :
    lm3LoB13bbb_evBoxOk 0 ⟨231, 247, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_7 :
    lm3LoB13bbb_evBoxOk 0 ⟨247, 263, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_8 :
    lm3LoB13bbb_evBoxOk 0 ⟨263, 279, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_9 :
    lm3LoB13bbb_evBoxOk 0 ⟨279, 295, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_10 :
    lm3LoB13bbb_evBoxOk 0 ⟨295, 311, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_11 :
    lm3LoB13bbb_evBoxOk 0 ⟨311, 327, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_12 :
    lm3LoB13bbb_evBoxOk 0 ⟨327, 343, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_13 :
    lm3LoB13bbb_evBoxOk 0 ⟨343, 359, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_14 :
    lm3LoB13bbb_evBoxOk 0 ⟨359, 375, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_15 :
    lm3LoB13bbb_evBoxOk 0 ⟨375, 391, 64, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_16 :
    lm3LoB13bbb_evBoxOk 0 ⟨391, 423, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_17 :
    lm3LoB13bbb_evBoxOk 0 ⟨423, 455, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_18 :
    lm3LoB13bbb_evBoxOk 0 ⟨455, 487, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_19 :
    lm3LoB13bbb_evBoxOk 0 ⟨487, 519, 64, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_20 :
    lm3LoB13bbb_evBoxOk 0 ⟨519, 551, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_21 :
    lm3LoB13bbb_evBoxOk 0 ⟨551, 583, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_22 :
    lm3LoB13bbb_evBoxOk 0 ⟨583, 615, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_23 :
    lm3LoB13bbb_evBoxOk 0 ⟨615, 647, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_24 :
    lm3LoB13bbb_evBoxOk 0 ⟨647, 679, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_25 :
    lm3LoB13bbb_evBoxOk 0 ⟨679, 743, 64, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_26 :
    lm3LoB13bbb_evBoxOk 0 ⟨743, 807, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_27 :
    lm3LoB13bbb_evBoxOk 0 ⟨807, 871, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_28 :
    lm3LoB13bbb_evBoxOk 0 ⟨871, 935, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_29 :
    lm3LoB13bbb_evBoxOk 0 ⟨935, 999, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_30 :
    lm3LoB13bbb_evBoxOk 0 ⟨999, 1063, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_31 :
    lm3LoB13bbb_evBoxOk 0 ⟨1063, 1127, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_32 :
    lm3LoB13bbb_evBoxOk 0 ⟨1127, 1191, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_33 :
    lm3LoB13bbb_evBoxOk 0 ⟨1191, 1255, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_34 :
    lm3LoB13bbb_evBoxOk 0 ⟨1255, 1319, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_35 :
    lm3LoB13bbb_evBoxOk 0 ⟨1319, 1383, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_36 :
    lm3LoB13bbb_evBoxOk 0 ⟨1383, 1511, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm3LoB13bbb_ev0_37 :
    lm3LoB13bbb_evBoxOk 0 ⟨1511, 1536, 64, 1, 1, 0⟩ = true := by
  decide +kernel
theorem lm3LoB13bbb_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13bbb_m11 lm3LoB13bbb_m12 lm3LoB13bbb_m22
      lm3LoB13bbb_m11Col lm3LoB13bbb_m12Col lm3LoB13bbb_m22Col
      lm3LoB13bbb_hsI lm3LoB13bbb_hσI lm3LoB13bbb_heI
      0 24 1 3 1 lm3LoB13bbb_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm3LoB13bbb_ev0_37 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
