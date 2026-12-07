/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a0Core

/-!
# Mixed Even Continuum Chunk 0 for `[0.5170, 0.5184] x [0.9000, 0.9500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [0..0]` for `botB2a0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2a0_ev0_0 :
    botB2a0_evBoxOk 0 ⟨24, 25, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_1 :
    botB2a0_evBoxOk 0 ⟨25, 26, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_2 :
    botB2a0_evBoxOk 0 ⟨26, 27, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_3 :
    botB2a0_evBoxOk 0 ⟨27, 28, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_4 :
    botB2a0_evBoxOk 0 ⟨28, 29, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_5 :
    botB2a0_evBoxOk 0 ⟨29, 31, 8, 18, 5, 2⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_6 :
    botB2a0_evBoxOk 0 ⟨31, 33, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_7 :
    botB2a0_evBoxOk 0 ⟨33, 35, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_8 :
    botB2a0_evBoxOk 0 ⟨35, 37, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_9 :
    botB2a0_evBoxOk 0 ⟨37, 39, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_10 :
    botB2a0_evBoxOk 0 ⟨39, 41, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_11 :
    botB2a0_evBoxOk 0 ⟨41, 43, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_12 :
    botB2a0_evBoxOk 0 ⟨43, 45, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_13 :
    botB2a0_evBoxOk 0 ⟨45, 47, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_14 :
    botB2a0_evBoxOk 0 ⟨47, 49, 8, 17, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_15 :
    botB2a0_evBoxOk 0 ⟨49, 51, 8, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_16 :
    botB2a0_evBoxOk 0 ⟨51, 55, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_17 :
    botB2a0_evBoxOk 0 ⟨55, 59, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_18 :
    botB2a0_evBoxOk 0 ⟨59, 63, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_19 :
    botB2a0_evBoxOk 0 ⟨63, 67, 8, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_20 :
    botB2a0_evBoxOk 0 ⟨67, 71, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_21 :
    botB2a0_evBoxOk 0 ⟨71, 75, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_22 :
    botB2a0_evBoxOk 0 ⟨75, 79, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_23 :
    botB2a0_evBoxOk 0 ⟨79, 87, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_24 :
    botB2a0_evBoxOk 0 ⟨87, 95, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_25 :
    botB2a0_evBoxOk 0 ⟨95, 103, 8, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_26 :
    botB2a0_evBoxOk 0 ⟨103, 111, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_27 :
    botB2a0_evBoxOk 0 ⟨111, 119, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_28 :
    botB2a0_evBoxOk 0 ⟨119, 127, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_29 :
    botB2a0_evBoxOk 0 ⟨127, 143, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_30 :
    botB2a0_evBoxOk 0 ⟨143, 159, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_31 :
    botB2a0_evBoxOk 0 ⟨159, 175, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_32 :
    botB2a0_evBoxOk 0 ⟨175, 191, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_33 :
    botB2a0_evBoxOk 0 ⟨191, 207, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_34 :
    botB2a0_evBoxOk 0 ⟨207, 223, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_35 :
    botB2a0_evBoxOk 0 ⟨223, 239, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_36 :
    botB2a0_evBoxOk 0 ⟨239, 271, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a0_ev0_37 :
    botB2a0_evBoxOk 0 ⟨271, 304, 8, 3, 3, 0⟩ = true := by
  decide +kernel
theorem botB2a0_ev0_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_m11 botB2a0_m12 botB2a0_m22
      botB2a0_m11Col botB2a0_m12Col botB2a0_m22Col
      botB2a0_hsI botB2a0_hσI botB2a0_heI
      0 38 1 3 1 botB2a0_ev0_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a0_ev0_37 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
