/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi11Core

/-!
# Mixed Even Continuum Chunk 2 for `[0.5030, 0.5060] x [0.9500, 1.0000]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm1Hi11` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi11_ev4_0 :
    lm1Hi11_evBoxOk 4 ⟨160, 161, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_1 :
    lm1Hi11_evBoxOk 4 ⟨161, 163, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_2 :
    lm1Hi11_evBoxOk 4 ⟨163, 165, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_3 :
    lm1Hi11_evBoxOk 4 ⟨165, 167, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_4 :
    lm1Hi11_evBoxOk 4 ⟨167, 171, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_5 :
    lm1Hi11_evBoxOk 4 ⟨171, 175, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_6 :
    lm1Hi11_evBoxOk 4 ⟨175, 179, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_7 :
    lm1Hi11_evBoxOk 4 ⟨179, 183, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_8 :
    lm1Hi11_evBoxOk 4 ⟨183, 187, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_9 :
    lm1Hi11_evBoxOk 4 ⟨187, 191, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_10 :
    lm1Hi11_evBoxOk 4 ⟨191, 195, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_11 :
    lm1Hi11_evBoxOk 4 ⟨195, 199, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_12 :
    lm1Hi11_evBoxOk 4 ⟨199, 203, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_13 :
    lm1Hi11_evBoxOk 4 ⟨203, 207, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_14 :
    lm1Hi11_evBoxOk 4 ⟨207, 211, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_15 :
    lm1Hi11_evBoxOk 4 ⟨211, 215, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_16 :
    lm1Hi11_evBoxOk 4 ⟨215, 223, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_17 :
    lm1Hi11_evBoxOk 4 ⟨223, 231, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_18 :
    lm1Hi11_evBoxOk 4 ⟨231, 239, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_19 :
    lm1Hi11_evBoxOk 4 ⟨239, 247, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_20 :
    lm1Hi11_evBoxOk 4 ⟨247, 255, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_21 :
    lm1Hi11_evBoxOk 4 ⟨255, 263, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_22 :
    lm1Hi11_evBoxOk 4 ⟨263, 271, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_23 :
    lm1Hi11_evBoxOk 4 ⟨271, 279, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_24 :
    lm1Hi11_evBoxOk 4 ⟨279, 287, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_25 :
    lm1Hi11_evBoxOk 4 ⟨287, 295, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_26 :
    lm1Hi11_evBoxOk 4 ⟨295, 303, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_27 :
    lm1Hi11_evBoxOk 4 ⟨303, 311, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_28 :
    lm1Hi11_evBoxOk 4 ⟨311, 327, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_29 :
    lm1Hi11_evBoxOk 4 ⟨327, 343, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_30 :
    lm1Hi11_evBoxOk 4 ⟨343, 359, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_31 :
    lm1Hi11_evBoxOk 4 ⟨359, 375, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_32 :
    lm1Hi11_evBoxOk 4 ⟨375, 391, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_33 :
    lm1Hi11_evBoxOk 4 ⟨391, 407, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_34 :
    lm1Hi11_evBoxOk 4 ⟨407, 423, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_35 :
    lm1Hi11_evBoxOk 4 ⟨423, 439, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_36 :
    lm1Hi11_evBoxOk 4 ⟨439, 455, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_37 :
    lm1Hi11_evBoxOk 4 ⟨455, 487, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_38 :
    lm1Hi11_evBoxOk 4 ⟨487, 519, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_39 :
    lm1Hi11_evBoxOk 4 ⟨519, 551, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_40 :
    lm1Hi11_evBoxOk 4 ⟨551, 583, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_41 :
    lm1Hi11_evBoxOk 4 ⟨583, 615, 32, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_42 :
    lm1Hi11_evBoxOk 4 ⟨615, 647, 32, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_43 :
    lm1Hi11_evBoxOk 4 ⟨647, 679, 32, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_44 :
    lm1Hi11_evBoxOk 4 ⟨679, 711, 32, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_45 :
    lm1Hi11_evBoxOk 4 ⟨711, 743, 32, 7, 2, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_46 :
    lm1Hi11_evBoxOk 4 ⟨743, 807, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_47 :
    lm1Hi11_evBoxOk 4 ⟨807, 871, 32, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_48 :
    lm1Hi11_evBoxOk 4 ⟨871, 935, 32, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_49 :
    lm1Hi11_evBoxOk 4 ⟨935, 999, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_50 :
    lm1Hi11_evBoxOk 4 ⟨999, 1063, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm1Hi11_ev4_51 :
    lm1Hi11_evBoxOk 4 ⟨1063, 1152, 32, 2, 2, 1⟩ = true := by
  decide +kernel
theorem lm1Hi11_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi11_m11 lm1Hi11_m12 lm1Hi11_m22
      lm1Hi11_m11Col lm1Hi11_m12Col lm1Hi11_m22Col
      lm1Hi11_hsI lm1Hi11_hσI lm1Hi11_heI
      4 36 1 5 1 lm1Hi11_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm1Hi11_ev4_51 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
