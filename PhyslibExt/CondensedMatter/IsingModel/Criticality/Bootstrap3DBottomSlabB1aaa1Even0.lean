/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa1Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5170, 0.5184] x [0.5250, 0.5500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `botB1aaa1` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB1aaa1_ev0_0 :
    botB1aaa1_evBoxOk 0 ⟨12, 13, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_1 :
    botB1aaa1_evBoxOk 0 ⟨13, 14, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_2 :
    botB1aaa1_evBoxOk 0 ⟨14, 15, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_3 :
    botB1aaa1_evBoxOk 0 ⟨15, 16, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_4 :
    botB1aaa1_evBoxOk 0 ⟨16, 17, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_5 :
    botB1aaa1_evBoxOk 0 ⟨17, 18, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_6 :
    botB1aaa1_evBoxOk 0 ⟨18, 19, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_7 :
    botB1aaa1_evBoxOk 0 ⟨19, 20, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_8 :
    botB1aaa1_evBoxOk 0 ⟨20, 21, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_9 :
    botB1aaa1_evBoxOk 0 ⟨21, 22, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_10 :
    botB1aaa1_evBoxOk 0 ⟨22, 23, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_11 :
    botB1aaa1_evBoxOk 0 ⟨23, 24, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_12 :
    botB1aaa1_evBoxOk 0 ⟨24, 25, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_13 :
    botB1aaa1_evBoxOk 0 ⟨25, 26, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_14 :
    botB1aaa1_evBoxOk 0 ⟨26, 27, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_15 :
    botB1aaa1_evBoxOk 0 ⟨27, 28, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_16 :
    botB1aaa1_evBoxOk 0 ⟨28, 29, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_17 :
    botB1aaa1_evBoxOk 0 ⟨29, 30, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_18 :
    botB1aaa1_evBoxOk 0 ⟨30, 31, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_19 :
    botB1aaa1_evBoxOk 0 ⟨31, 33, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_20 :
    botB1aaa1_evBoxOk 0 ⟨33, 35, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_21 :
    botB1aaa1_evBoxOk 0 ⟨35, 37, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_22 :
    botB1aaa1_evBoxOk 0 ⟨37, 39, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_23 :
    botB1aaa1_evBoxOk 0 ⟨39, 41, 4, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_24 :
    botB1aaa1_evBoxOk 0 ⟨41, 45, 4, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem botB1aaa1_ev0_25 :
    botB1aaa1_evBoxOk 0 ⟨45, 48, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem botB1aaa1_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 9 s20_sqrt2I
      botB1aaa1_m11 botB1aaa1_m12 botB1aaa1_m22
      botB1aaa1_m11Col botB1aaa1_m12Col botB1aaa1_m22Col
      botB1aaa1_hsI botB1aaa1_hσI botB1aaa1_heI
      0 12 1 3 1 botB1aaa1_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_ev0_25 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
