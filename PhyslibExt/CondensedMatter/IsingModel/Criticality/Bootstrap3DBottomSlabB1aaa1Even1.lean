/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa1Core

/-!
# Mixed Even Continuum Chunk 1 for `[0.5170, 0.5184] x [0.5250, 0.5500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..4]` for `botB1aaa1` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB1aaa1_ev2_0 :
    botB1aaa1_evBoxOk 2 ⟨192, 193, 64, 6, 6, 2⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_1 :
    botB1aaa1_evBoxOk 2 ⟨193, 195, 64, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_2 :
    botB1aaa1_evBoxOk 2 ⟨195, 199, 64, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_3 :
    botB1aaa1_evBoxOk 2 ⟨199, 207, 64, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_4 :
    botB1aaa1_evBoxOk 2 ⟨207, 215, 64, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_5 :
    botB1aaa1_evBoxOk 2 ⟨215, 231, 64, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_6 :
    botB1aaa1_evBoxOk 2 ⟨231, 247, 64, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_7 :
    botB1aaa1_evBoxOk 2 ⟨247, 263, 64, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_8 :
    botB1aaa1_evBoxOk 2 ⟨263, 279, 64, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_9 :
    botB1aaa1_evBoxOk 2 ⟨279, 295, 64, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_10 :
    botB1aaa1_evBoxOk 2 ⟨295, 311, 64, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_11 :
    botB1aaa1_evBoxOk 2 ⟨311, 327, 64, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_12 :
    botB1aaa1_evBoxOk 2 ⟨327, 343, 64, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_13 :
    botB1aaa1_evBoxOk 2 ⟨343, 359, 64, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_14 :
    botB1aaa1_evBoxOk 2 ⟨359, 375, 64, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_15 :
    botB1aaa1_evBoxOk 2 ⟨375, 391, 64, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_16 :
    botB1aaa1_evBoxOk 2 ⟨391, 407, 64, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_17 :
    botB1aaa1_evBoxOk 2 ⟨407, 423, 64, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_18 :
    botB1aaa1_evBoxOk 2 ⟨423, 439, 64, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_19 :
    botB1aaa1_evBoxOk 2 ⟨439, 455, 64, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_20 :
    botB1aaa1_evBoxOk 2 ⟨455, 471, 64, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_21 :
    botB1aaa1_evBoxOk 2 ⟨471, 487, 64, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_22 :
    botB1aaa1_evBoxOk 2 ⟨487, 519, 64, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_23 :
    botB1aaa1_evBoxOk 2 ⟨519, 551, 64, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_24 :
    botB1aaa1_evBoxOk 2 ⟨551, 583, 64, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_25 :
    botB1aaa1_evBoxOk 2 ⟨583, 615, 64, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_26 :
    botB1aaa1_evBoxOk 2 ⟨615, 647, 64, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_27 :
    botB1aaa1_evBoxOk 2 ⟨647, 711, 64, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev2_28 :
    botB1aaa1_evBoxOk 2 ⟨711, 768, 64, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB1aaa1_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      botB1aaa1_m11 botB1aaa1_m12 botB1aaa1_m22
      botB1aaa1_m11Col botB1aaa1_m12Col botB1aaa1_m22Col
      botB1aaa1_hsI botB1aaa1_hσI botB1aaa1_heI
      2 12 1 3 1 botB1aaa1_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev2_28 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem botB1aaa1_ev4_0 :
    botB1aaa1_evBoxOk 4 ⟨40, 41, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev4_1 :
    botB1aaa1_evBoxOk 4 ⟨41, 43, 8, 4, 4, 2⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev4_2 :
    botB1aaa1_evBoxOk 4 ⟨43, 45, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev4_3 :
    botB1aaa1_evBoxOk 4 ⟨45, 47, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev4_4 :
    botB1aaa1_evBoxOk 4 ⟨47, 49, 8, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev4_5 :
    botB1aaa1_evBoxOk 4 ⟨49, 51, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev4_6 :
    botB1aaa1_evBoxOk 4 ⟨51, 53, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev4_7 :
    botB1aaa1_evBoxOk 4 ⟨53, 55, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev4_8 :
    botB1aaa1_evBoxOk 4 ⟨55, 57, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev4_9 :
    botB1aaa1_evBoxOk 4 ⟨57, 59, 8, 3, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev4_10 :
    botB1aaa1_evBoxOk 4 ⟨59, 63, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev4_11 :
    botB1aaa1_evBoxOk 4 ⟨63, 67, 8, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev4_12 :
    botB1aaa1_evBoxOk 4 ⟨67, 71, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev4_13 :
    botB1aaa1_evBoxOk 4 ⟨71, 75, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev4_14 :
    botB1aaa1_evBoxOk 4 ⟨75, 79, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev4_15 :
    botB1aaa1_evBoxOk 4 ⟨79, 87, 8, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev4_16 :
    botB1aaa1_evBoxOk 4 ⟨87, 96, 8, 1, 1, 1⟩ = true := by
  decide +kernel
theorem botB1aaa1_ev4_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      botB1aaa1_m11 botB1aaa1_m12 botB1aaa1_m22
      botB1aaa1_m11Col botB1aaa1_m12Col botB1aaa1_m22Col
      botB1aaa1_hsI botB1aaa1_hσI botB1aaa1_heI
      4 12 1 5 1 botB1aaa1_ev4_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev4_16 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
