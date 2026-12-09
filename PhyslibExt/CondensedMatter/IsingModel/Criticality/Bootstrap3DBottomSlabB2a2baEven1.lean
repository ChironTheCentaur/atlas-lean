/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2baCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5170, 0.5184] x [1.0250, 1.0375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `botB2a2ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2a2ba_ev2_0 :
    botB2a2ba_evBoxOk 2 ⟨96, 97, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_1 :
    botB2a2ba_evBoxOk 2 ⟨97, 99, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_2 :
    botB2a2ba_evBoxOk 2 ⟨99, 103, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_3 :
    botB2a2ba_evBoxOk 2 ⟨103, 107, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_4 :
    botB2a2ba_evBoxOk 2 ⟨107, 111, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_5 :
    botB2a2ba_evBoxOk 2 ⟨111, 115, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_6 :
    botB2a2ba_evBoxOk 2 ⟨115, 119, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_7 :
    botB2a2ba_evBoxOk 2 ⟨119, 123, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_8 :
    botB2a2ba_evBoxOk 2 ⟨123, 127, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_9 :
    botB2a2ba_evBoxOk 2 ⟨127, 131, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_10 :
    botB2a2ba_evBoxOk 2 ⟨131, 135, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_11 :
    botB2a2ba_evBoxOk 2 ⟨135, 139, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_12 :
    botB2a2ba_evBoxOk 2 ⟨139, 143, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_13 :
    botB2a2ba_evBoxOk 2 ⟨143, 147, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_14 :
    botB2a2ba_evBoxOk 2 ⟨147, 151, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_15 :
    botB2a2ba_evBoxOk 2 ⟨151, 155, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_16 :
    botB2a2ba_evBoxOk 2 ⟨155, 159, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_17 :
    botB2a2ba_evBoxOk 2 ⟨159, 163, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_18 :
    botB2a2ba_evBoxOk 2 ⟨163, 167, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_19 :
    botB2a2ba_evBoxOk 2 ⟨167, 171, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_20 :
    botB2a2ba_evBoxOk 2 ⟨171, 175, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_21 :
    botB2a2ba_evBoxOk 2 ⟨175, 179, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_22 :
    botB2a2ba_evBoxOk 2 ⟨179, 183, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_23 :
    botB2a2ba_evBoxOk 2 ⟨183, 187, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_24 :
    botB2a2ba_evBoxOk 2 ⟨187, 191, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_25 :
    botB2a2ba_evBoxOk 2 ⟨191, 195, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_26 :
    botB2a2ba_evBoxOk 2 ⟨195, 199, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_27 :
    botB2a2ba_evBoxOk 2 ⟨199, 207, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_28 :
    botB2a2ba_evBoxOk 2 ⟨207, 215, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_29 :
    botB2a2ba_evBoxOk 2 ⟨215, 223, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_30 :
    botB2a2ba_evBoxOk 2 ⟨223, 231, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_31 :
    botB2a2ba_evBoxOk 2 ⟨231, 239, 32, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_32 :
    botB2a2ba_evBoxOk 2 ⟨239, 255, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_33 :
    botB2a2ba_evBoxOk 2 ⟨255, 271, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_34 :
    botB2a2ba_evBoxOk 2 ⟨271, 287, 32, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_35 :
    botB2a2ba_evBoxOk 2 ⟨287, 303, 32, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_36 :
    botB2a2ba_evBoxOk 2 ⟨303, 319, 32, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_37 :
    botB2a2ba_evBoxOk 2 ⟨319, 335, 32, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_38 :
    botB2a2ba_evBoxOk 2 ⟨335, 367, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_39 :
    botB2a2ba_evBoxOk 2 ⟨367, 399, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_40 :
    botB2a2ba_evBoxOk 2 ⟨399, 431, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_41 :
    botB2a2ba_evBoxOk 2 ⟨431, 463, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_42 :
    botB2a2ba_evBoxOk 2 ⟨463, 495, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_43 :
    botB2a2ba_evBoxOk 2 ⟨495, 527, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_44 :
    botB2a2ba_evBoxOk 2 ⟨527, 591, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_45 :
    botB2a2ba_evBoxOk 2 ⟨591, 655, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_46 :
    botB2a2ba_evBoxOk 2 ⟨655, 719, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_47 :
    botB2a2ba_evBoxOk 2 ⟨719, 783, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_48 :
    botB2a2ba_evBoxOk 2 ⟨783, 847, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_49 :
    botB2a2ba_evBoxOk 2 ⟨847, 911, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_50 :
    botB2a2ba_evBoxOk 2 ⟨911, 1039, 32, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_51 :
    botB2a2ba_evBoxOk 2 ⟨2078, 2255, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2ba_ev2_52 :
    botB2a2ba_evBoxOk 2 ⟨2255, 2432, 64, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2a2ba_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2ba_m11 botB2a2ba_m12 botB2a2ba_m22
      botB2a2ba_m11Col botB2a2ba_m12Col botB2a2ba_m22Col
      botB2a2ba_hsI botB2a2ba_hσI botB2a2ba_heI
      2 38 1 3 1 botB2a2ba_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_ev2_52 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
