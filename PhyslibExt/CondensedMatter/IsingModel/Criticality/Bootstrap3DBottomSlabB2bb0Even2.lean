/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb0Core

/-!
# Mixed Even Continuum Chunk 2 for `[0.5170, 0.5184] x [1.125000, 1.162500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `botB2bb0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb0_ev4_0 :
    botB2bb0_evBoxOk 4 ⟨160, 161, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_1 :
    botB2bb0_evBoxOk 4 ⟨161, 163, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_2 :
    botB2bb0_evBoxOk 4 ⟨163, 165, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_3 :
    botB2bb0_evBoxOk 4 ⟨165, 167, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_4 :
    botB2bb0_evBoxOk 4 ⟨167, 169, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_5 :
    botB2bb0_evBoxOk 4 ⟨169, 171, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_6 :
    botB2bb0_evBoxOk 4 ⟨171, 175, 32, 16, 5, 2⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_7 :
    botB2bb0_evBoxOk 4 ⟨175, 179, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_8 :
    botB2bb0_evBoxOk 4 ⟨179, 183, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_9 :
    botB2bb0_evBoxOk 4 ⟨183, 187, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_10 :
    botB2bb0_evBoxOk 4 ⟨187, 191, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_11 :
    botB2bb0_evBoxOk 4 ⟨191, 195, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_12 :
    botB2bb0_evBoxOk 4 ⟨195, 199, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_13 :
    botB2bb0_evBoxOk 4 ⟨199, 203, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_14 :
    botB2bb0_evBoxOk 4 ⟨203, 207, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_15 :
    botB2bb0_evBoxOk 4 ⟨207, 211, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_16 :
    botB2bb0_evBoxOk 4 ⟨211, 215, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_17 :
    botB2bb0_evBoxOk 4 ⟨215, 219, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_18 :
    botB2bb0_evBoxOk 4 ⟨219, 223, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_19 :
    botB2bb0_evBoxOk 4 ⟨223, 227, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_20 :
    botB2bb0_evBoxOk 4 ⟨227, 231, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_21 :
    botB2bb0_evBoxOk 4 ⟨231, 235, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_22 :
    botB2bb0_evBoxOk 4 ⟨235, 239, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_23 :
    botB2bb0_evBoxOk 4 ⟨239, 243, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_24 :
    botB2bb0_evBoxOk 4 ⟨243, 247, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_25 :
    botB2bb0_evBoxOk 4 ⟨247, 251, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_26 :
    botB2bb0_evBoxOk 4 ⟨251, 255, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_27 :
    botB2bb0_evBoxOk 4 ⟨255, 263, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_28 :
    botB2bb0_evBoxOk 4 ⟨263, 271, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_29 :
    botB2bb0_evBoxOk 4 ⟨271, 279, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_30 :
    botB2bb0_evBoxOk 4 ⟨279, 287, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_31 :
    botB2bb0_evBoxOk 4 ⟨287, 295, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_32 :
    botB2bb0_evBoxOk 4 ⟨295, 303, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_33 :
    botB2bb0_evBoxOk 4 ⟨303, 311, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_34 :
    botB2bb0_evBoxOk 4 ⟨311, 327, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_35 :
    botB2bb0_evBoxOk 4 ⟨327, 343, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_36 :
    botB2bb0_evBoxOk 4 ⟨343, 359, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_37 :
    botB2bb0_evBoxOk 4 ⟨359, 375, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_38 :
    botB2bb0_evBoxOk 4 ⟨375, 391, 32, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_39 :
    botB2bb0_evBoxOk 4 ⟨391, 407, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_40 :
    botB2bb0_evBoxOk 4 ⟨407, 423, 32, 12, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_41 :
    botB2bb0_evBoxOk 4 ⟨423, 455, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_42 :
    botB2bb0_evBoxOk 4 ⟨455, 487, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_43 :
    botB2bb0_evBoxOk 4 ⟨487, 519, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_44 :
    botB2bb0_evBoxOk 4 ⟨519, 551, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_45 :
    botB2bb0_evBoxOk 4 ⟨551, 583, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_46 :
    botB2bb0_evBoxOk 4 ⟨583, 615, 32, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_47 :
    botB2bb0_evBoxOk 4 ⟨615, 647, 32, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_48 :
    botB2bb0_evBoxOk 4 ⟨647, 679, 32, 8, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_49 :
    botB2bb0_evBoxOk 4 ⟨679, 743, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_50 :
    botB2bb0_evBoxOk 4 ⟨743, 807, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_51 :
    botB2bb0_evBoxOk 4 ⟨807, 871, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_52 :
    botB2bb0_evBoxOk 4 ⟨871, 935, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_53 :
    botB2bb0_evBoxOk 4 ⟨935, 999, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_54 :
    botB2bb0_evBoxOk 4 ⟨999, 1063, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb0_ev4_55 :
    botB2bb0_evBoxOk 4 ⟨1063, 1152, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2bb0_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_m11 botB2bb0_m12 botB2bb0_m22
      botB2bb0_m11Col botB2bb0_m12Col botB2bb0_m22Col
      botB2bb0_hsI botB2bb0_hσI botB2bb0_heI
      4 36 1 5 1 botB2bb0_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb0_ev4_55 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
