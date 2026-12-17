/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbaCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5170, 0.5184] x [1.190625, 1.195312]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `botB2bb1bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb1bba_ev4_0 :
    botB2bb1bba_evBoxOk 4 ⟨160, 161, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_1 :
    botB2bb1bba_evBoxOk 4 ⟨161, 163, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_2 :
    botB2bb1bba_evBoxOk 4 ⟨163, 165, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_3 :
    botB2bb1bba_evBoxOk 4 ⟨165, 167, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_4 :
    botB2bb1bba_evBoxOk 4 ⟨167, 169, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_5 :
    botB2bb1bba_evBoxOk 4 ⟨169, 171, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_6 :
    botB2bb1bba_evBoxOk 4 ⟨171, 173, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_7 :
    botB2bb1bba_evBoxOk 4 ⟨173, 175, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_8 :
    botB2bb1bba_evBoxOk 4 ⟨175, 177, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_9 :
    botB2bb1bba_evBoxOk 4 ⟨177, 179, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_10 :
    botB2bb1bba_evBoxOk 4 ⟨179, 181, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_11 :
    botB2bb1bba_evBoxOk 4 ⟨181, 185, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_12 :
    botB2bb1bba_evBoxOk 4 ⟨185, 189, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_13 :
    botB2bb1bba_evBoxOk 4 ⟨189, 193, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_14 :
    botB2bb1bba_evBoxOk 4 ⟨193, 197, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_15 :
    botB2bb1bba_evBoxOk 4 ⟨197, 201, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_16 :
    botB2bb1bba_evBoxOk 4 ⟨201, 205, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_17 :
    botB2bb1bba_evBoxOk 4 ⟨205, 209, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_18 :
    botB2bb1bba_evBoxOk 4 ⟨209, 213, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_19 :
    botB2bb1bba_evBoxOk 4 ⟨213, 217, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_20 :
    botB2bb1bba_evBoxOk 4 ⟨217, 221, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_21 :
    botB2bb1bba_evBoxOk 4 ⟨221, 225, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_22 :
    botB2bb1bba_evBoxOk 4 ⟨225, 229, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_23 :
    botB2bb1bba_evBoxOk 4 ⟨229, 233, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_24 :
    botB2bb1bba_evBoxOk 4 ⟨233, 235, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_25 :
    botB2bb1bba_evBoxOk 4 ⟨235, 237, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_26 :
    botB2bb1bba_evBoxOk 4 ⟨237, 241, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_27 :
    botB2bb1bba_evBoxOk 4 ⟨241, 245, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_28 :
    botB2bb1bba_evBoxOk 4 ⟨245, 249, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_29 :
    botB2bb1bba_evBoxOk 4 ⟨249, 253, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_30 :
    botB2bb1bba_evBoxOk 4 ⟨253, 257, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_31 :
    botB2bb1bba_evBoxOk 4 ⟨257, 261, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_32 :
    botB2bb1bba_evBoxOk 4 ⟨261, 265, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_33 :
    botB2bb1bba_evBoxOk 4 ⟨265, 269, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_34 :
    botB2bb1bba_evBoxOk 4 ⟨269, 277, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_35 :
    botB2bb1bba_evBoxOk 4 ⟨277, 285, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_36 :
    botB2bb1bba_evBoxOk 4 ⟨285, 293, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_37 :
    botB2bb1bba_evBoxOk 4 ⟨293, 301, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_38 :
    botB2bb1bba_evBoxOk 4 ⟨301, 309, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_39 :
    botB2bb1bba_evBoxOk 4 ⟨309, 317, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_40 :
    botB2bb1bba_evBoxOk 4 ⟨317, 333, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_41 :
    botB2bb1bba_evBoxOk 4 ⟨333, 349, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_42 :
    botB2bb1bba_evBoxOk 4 ⟨349, 365, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_43 :
    botB2bb1bba_evBoxOk 4 ⟨365, 381, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_44 :
    botB2bb1bba_evBoxOk 4 ⟨381, 397, 32, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_45 :
    botB2bb1bba_evBoxOk 4 ⟨397, 413, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_46 :
    botB2bb1bba_evBoxOk 4 ⟨413, 429, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_47 :
    botB2bb1bba_evBoxOk 4 ⟨429, 461, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_48 :
    botB2bb1bba_evBoxOk 4 ⟨461, 493, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_49 :
    botB2bb1bba_evBoxOk 4 ⟨493, 525, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_50 :
    botB2bb1bba_evBoxOk 4 ⟨525, 557, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_51 :
    botB2bb1bba_evBoxOk 4 ⟨557, 589, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_52 :
    botB2bb1bba_evBoxOk 4 ⟨589, 621, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_53 :
    botB2bb1bba_evBoxOk 4 ⟨621, 653, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_54 :
    botB2bb1bba_evBoxOk 4 ⟨653, 685, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_55 :
    botB2bb1bba_evBoxOk 4 ⟨685, 749, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_56 :
    botB2bb1bba_evBoxOk 4 ⟨749, 813, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_57 :
    botB2bb1bba_evBoxOk 4 ⟨813, 877, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_58 :
    botB2bb1bba_evBoxOk 4 ⟨877, 941, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_59 :
    botB2bb1bba_evBoxOk 4 ⟨941, 1005, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_60 :
    botB2bb1bba_evBoxOk 4 ⟨1005, 1069, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_ev4_61 :
    botB2bb1bba_evBoxOk 4 ⟨1069, 1152, 32, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2bb1bba_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_m11 botB2bb1bba_m12 botB2bb1bba_m22
      botB2bb1bba_m11Col botB2bb1bba_m12Col botB2bb1bba_m22Col
      botB2bb1bba_hsI botB2bb1bba_hσI botB2bb1bba_heI
      4 36 1 5 1 botB2bb1bba_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_ev4_61 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
