/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2bbCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5170, 0.5184] x [1.0375, 1.0500]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `botB2a2bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2a2bb_ev2_0 :
    botB2a2bb_evBoxOk 2 ⟨192, 193, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_1 :
    botB2a2bb_evBoxOk 2 ⟨193, 195, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_2 :
    botB2a2bb_evBoxOk 2 ⟨195, 199, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_3 :
    botB2a2bb_evBoxOk 2 ⟨199, 207, 64, 18, 6, 2⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_4 :
    botB2a2bb_evBoxOk 2 ⟨207, 215, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_5 :
    botB2a2bb_evBoxOk 2 ⟨215, 223, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_6 :
    botB2a2bb_evBoxOk 2 ⟨223, 231, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_7 :
    botB2a2bb_evBoxOk 2 ⟨231, 239, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_8 :
    botB2a2bb_evBoxOk 2 ⟨239, 247, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_9 :
    botB2a2bb_evBoxOk 2 ⟨247, 255, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_10 :
    botB2a2bb_evBoxOk 2 ⟨255, 263, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_11 :
    botB2a2bb_evBoxOk 2 ⟨263, 271, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_12 :
    botB2a2bb_evBoxOk 2 ⟨271, 279, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_13 :
    botB2a2bb_evBoxOk 2 ⟨279, 287, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_14 :
    botB2a2bb_evBoxOk 2 ⟨287, 295, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_15 :
    botB2a2bb_evBoxOk 2 ⟨295, 303, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_16 :
    botB2a2bb_evBoxOk 2 ⟨303, 311, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_17 :
    botB2a2bb_evBoxOk 2 ⟨311, 319, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_18 :
    botB2a2bb_evBoxOk 2 ⟨319, 327, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_19 :
    botB2a2bb_evBoxOk 2 ⟨327, 335, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_20 :
    botB2a2bb_evBoxOk 2 ⟨335, 343, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_21 :
    botB2a2bb_evBoxOk 2 ⟨343, 347, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_22 :
    botB2a2bb_evBoxOk 2 ⟨347, 351, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_23 :
    botB2a2bb_evBoxOk 2 ⟨351, 355, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_24 :
    botB2a2bb_evBoxOk 2 ⟨355, 359, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_25 :
    botB2a2bb_evBoxOk 2 ⟨359, 363, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_26 :
    botB2a2bb_evBoxOk 2 ⟨363, 367, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_27 :
    botB2a2bb_evBoxOk 2 ⟨367, 371, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_28 :
    botB2a2bb_evBoxOk 2 ⟨371, 379, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_29 :
    botB2a2bb_evBoxOk 2 ⟨379, 387, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_30 :
    botB2a2bb_evBoxOk 2 ⟨387, 395, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_31 :
    botB2a2bb_evBoxOk 2 ⟨395, 403, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_32 :
    botB2a2bb_evBoxOk 2 ⟨403, 419, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_33 :
    botB2a2bb_evBoxOk 2 ⟨419, 435, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_34 :
    botB2a2bb_evBoxOk 2 ⟨435, 451, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_35 :
    botB2a2bb_evBoxOk 2 ⟨451, 467, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_36 :
    botB2a2bb_evBoxOk 2 ⟨467, 483, 64, 16, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_37 :
    botB2a2bb_evBoxOk 2 ⟨483, 515, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_38 :
    botB2a2bb_evBoxOk 2 ⟨515, 547, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_39 :
    botB2a2bb_evBoxOk 2 ⟨547, 579, 64, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_40 :
    botB2a2bb_evBoxOk 2 ⟨579, 611, 64, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_41 :
    botB2a2bb_evBoxOk 2 ⟨611, 643, 64, 15, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_42 :
    botB2a2bb_evBoxOk 2 ⟨643, 675, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_43 :
    botB2a2bb_evBoxOk 2 ⟨675, 739, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_44 :
    botB2a2bb_evBoxOk 2 ⟨739, 803, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_45 :
    botB2a2bb_evBoxOk 2 ⟨803, 867, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_46 :
    botB2a2bb_evBoxOk 2 ⟨867, 931, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_47 :
    botB2a2bb_evBoxOk 2 ⟨931, 995, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_48 :
    botB2a2bb_evBoxOk 2 ⟨995, 1059, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_49 :
    botB2a2bb_evBoxOk 2 ⟨1059, 1187, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_50 :
    botB2a2bb_evBoxOk 2 ⟨1187, 1315, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_51 :
    botB2a2bb_evBoxOk 2 ⟨1315, 1443, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_52 :
    botB2a2bb_evBoxOk 2 ⟨1443, 1571, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_53 :
    botB2a2bb_evBoxOk 2 ⟨1571, 1699, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_54 :
    botB2a2bb_evBoxOk 2 ⟨1699, 1827, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_55 :
    botB2a2bb_evBoxOk 2 ⟨1827, 2083, 64, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_56 :
    botB2a2bb_evBoxOk 2 ⟨4166, 4515, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem botB2a2bb_ev2_57 :
    botB2a2bb_evBoxOk 2 ⟨4515, 4864, 128, 2, 2, 0⟩ = true := by
  decide +kernel
theorem botB2a2bb_ev2_ok :
    checkEvenSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2bb_m11 botB2a2bb_m12 botB2a2bb_m22
      botB2a2bb_m11Col botB2a2bb_m12Col botB2a2bb_m22Col
      botB2a2bb_hsI botB2a2bb_hσI botB2a2bb_heI
      2 38 1 3 1 botB2a2bb_ev2_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) botB2a2bb_ev2_57 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
