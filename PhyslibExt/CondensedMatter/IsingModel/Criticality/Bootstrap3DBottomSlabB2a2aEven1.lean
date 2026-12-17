/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2aCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5170, 0.5184] x [1.0000, 1.0250]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `botB2a2a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2a2a_ev2_0 :
    botB2a2a_evBoxOk 2 ⟨48, 49, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_1 :
    botB2a2a_evBoxOk 2 ⟨49, 50, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_2 :
    botB2a2a_evBoxOk 2 ⟨25, 26, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_3 :
    botB2a2a_evBoxOk 2 ⟨26, 27, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_4 :
    botB2a2a_evBoxOk 2 ⟨27, 28, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_5 :
    botB2a2a_evBoxOk 2 ⟨28, 29, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_6 :
    botB2a2a_evBoxOk 2 ⟨29, 30, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_7 :
    botB2a2a_evBoxOk 2 ⟨30, 31, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_8 :
    botB2a2a_evBoxOk 2 ⟨31, 32, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_9 :
    botB2a2a_evBoxOk 2 ⟨32, 33, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_10 :
    botB2a2a_evBoxOk 2 ⟨33, 34, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_11 :
    botB2a2a_evBoxOk 2 ⟨34, 35, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_12 :
    botB2a2a_evBoxOk 2 ⟨35, 36, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_13 :
    botB2a2a_evBoxOk 2 ⟨36, 37, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_14 :
    botB2a2a_evBoxOk 2 ⟨37, 38, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_15 :
    botB2a2a_evBoxOk 2 ⟨38, 39, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_16 :
    botB2a2a_evBoxOk 2 ⟨39, 40, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_17 :
    botB2a2a_evBoxOk 2 ⟨40, 41, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_18 :
    botB2a2a_evBoxOk 2 ⟨41, 42, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_19 :
    botB2a2a_evBoxOk 2 ⟨42, 43, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_20 :
    botB2a2a_evBoxOk 2 ⟨43, 44, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_21 :
    botB2a2a_evBoxOk 2 ⟨44, 45, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_22 :
    botB2a2a_evBoxOk 2 ⟨45, 46, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_23 :
    botB2a2a_evBoxOk 2 ⟨46, 47, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_24 :
    botB2a2a_evBoxOk 2 ⟨47, 48, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_25 :
    botB2a2a_evBoxOk 2 ⟨48, 49, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_26 :
    botB2a2a_evBoxOk 2 ⟨49, 51, 8, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_27 :
    botB2a2a_evBoxOk 2 ⟨51, 53, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_28 :
    botB2a2a_evBoxOk 2 ⟨53, 55, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_29 :
    botB2a2a_evBoxOk 2 ⟨55, 57, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_30 :
    botB2a2a_evBoxOk 2 ⟨57, 59, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_31 :
    botB2a2a_evBoxOk 2 ⟨59, 63, 8, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_32 :
    botB2a2a_evBoxOk 2 ⟨63, 67, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_33 :
    botB2a2a_evBoxOk 2 ⟨67, 71, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_34 :
    botB2a2a_evBoxOk 2 ⟨71, 75, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_35 :
    botB2a2a_evBoxOk 2 ⟨75, 79, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_36 :
    botB2a2a_evBoxOk 2 ⟨79, 83, 8, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_37 :
    botB2a2a_evBoxOk 2 ⟨83, 91, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_38 :
    botB2a2a_evBoxOk 2 ⟨91, 99, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_39 :
    botB2a2a_evBoxOk 2 ⟨99, 107, 8, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_40 :
    botB2a2a_evBoxOk 2 ⟨107, 115, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_41 :
    botB2a2a_evBoxOk 2 ⟨115, 123, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_42 :
    botB2a2a_evBoxOk 2 ⟨123, 131, 8, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_43 :
    botB2a2a_evBoxOk 2 ⟨131, 147, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_44 :
    botB2a2a_evBoxOk 2 ⟨147, 163, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_45 :
    botB2a2a_evBoxOk 2 ⟨163, 179, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_46 :
    botB2a2a_evBoxOk 2 ⟨179, 195, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_47 :
    botB2a2a_evBoxOk 2 ⟨195, 211, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_48 :
    botB2a2a_evBoxOk 2 ⟨211, 227, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_49 :
    botB2a2a_evBoxOk 2 ⟨227, 243, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_50 :
    botB2a2a_evBoxOk 2 ⟨243, 275, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a2a_ev2_51 :
    botB2a2a_evBoxOk 2 ⟨275, 304, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2a2a_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2a_m11 botB2a2a_m12 botB2a2a_m22
      botB2a2a_m11Col botB2a2a_m12Col botB2a2a_m22Col
      botB2a2a_hsI botB2a2a_hσI botB2a2a_heI
      2 38 1 3 1 botB2a2a_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2a_ev2_51 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
