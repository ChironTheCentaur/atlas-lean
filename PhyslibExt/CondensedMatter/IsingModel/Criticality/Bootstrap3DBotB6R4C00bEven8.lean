/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C00bCore

/-!
# Mixed Even Chunk 8 for `[0.517175,0.51735]x[1.3986,1.3988]` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..16]` for `b6r4c_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4c_00b_ev16_0 :
    b6r4c_00b_evBoxOk 16 ⟨272, 273, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_1 :
    b6r4c_00b_evBoxOk 16 ⟨273, 274, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_2 :
    b6r4c_00b_evBoxOk 16 ⟨274, 275, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_3 :
    b6r4c_00b_evBoxOk 16 ⟨275, 277, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_4 :
    b6r4c_00b_evBoxOk 16 ⟨277, 279, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_5 :
    b6r4c_00b_evBoxOk 16 ⟨279, 281, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_6 :
    b6r4c_00b_evBoxOk 16 ⟨281, 283, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_7 :
    b6r4c_00b_evBoxOk 16 ⟨283, 285, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_8 :
    b6r4c_00b_evBoxOk 16 ⟨285, 287, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_9 :
    b6r4c_00b_evBoxOk 16 ⟨287, 289, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_10 :
    b6r4c_00b_evBoxOk 16 ⟨289, 291, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_11 :
    b6r4c_00b_evBoxOk 16 ⟨291, 293, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_12 :
    b6r4c_00b_evBoxOk 16 ⟨293, 295, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_13 :
    b6r4c_00b_evBoxOk 16 ⟨295, 299, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_14 :
    b6r4c_00b_evBoxOk 16 ⟨299, 303, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_15 :
    b6r4c_00b_evBoxOk 16 ⟨303, 307, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_16 :
    b6r4c_00b_evBoxOk 16 ⟨307, 311, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_17 :
    b6r4c_00b_evBoxOk 16 ⟨311, 315, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_18 :
    b6r4c_00b_evBoxOk 16 ⟨315, 319, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_19 :
    b6r4c_00b_evBoxOk 16 ⟨319, 323, 16, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_20 :
    b6r4c_00b_evBoxOk 16 ⟨323, 327, 16, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_21 :
    b6r4c_00b_evBoxOk 16 ⟨327, 331, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_22 :
    b6r4c_00b_evBoxOk 16 ⟨331, 335, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_23 :
    b6r4c_00b_evBoxOk 16 ⟨335, 339, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_24 :
    b6r4c_00b_evBoxOk 16 ⟨339, 343, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_25 :
    b6r4c_00b_evBoxOk 16 ⟨343, 347, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_26 :
    b6r4c_00b_evBoxOk 16 ⟨347, 351, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_27 :
    b6r4c_00b_evBoxOk 16 ⟨351, 355, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_28 :
    b6r4c_00b_evBoxOk 16 ⟨355, 359, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_29 :
    b6r4c_00b_evBoxOk 16 ⟨359, 363, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_30 :
    b6r4c_00b_evBoxOk 16 ⟨363, 371, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_31 :
    b6r4c_00b_evBoxOk 16 ⟨371, 379, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_32 :
    b6r4c_00b_evBoxOk 16 ⟨379, 387, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_33 :
    b6r4c_00b_evBoxOk 16 ⟨387, 395, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_34 :
    b6r4c_00b_evBoxOk 16 ⟨395, 403, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_35 :
    b6r4c_00b_evBoxOk 16 ⟨403, 411, 16, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_36 :
    b6r4c_00b_evBoxOk 16 ⟨411, 419, 16, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_37 :
    b6r4c_00b_evBoxOk 16 ⟨419, 427, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_38 :
    b6r4c_00b_evBoxOk 16 ⟨427, 435, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_39 :
    b6r4c_00b_evBoxOk 16 ⟨435, 443, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_40 :
    b6r4c_00b_evBoxOk 16 ⟨443, 451, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_41 :
    b6r4c_00b_evBoxOk 16 ⟨451, 459, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_42 :
    b6r4c_00b_evBoxOk 16 ⟨459, 467, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_43 :
    b6r4c_00b_evBoxOk 16 ⟨467, 475, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_44 :
    b6r4c_00b_evBoxOk 16 ⟨475, 483, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_45 :
    b6r4c_00b_evBoxOk 16 ⟨483, 491, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_46 :
    b6r4c_00b_evBoxOk 16 ⟨491, 499, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_47 :
    b6r4c_00b_evBoxOk 16 ⟨499, 507, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_48 :
    b6r4c_00b_evBoxOk 16 ⟨507, 515, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_49 :
    b6r4c_00b_evBoxOk 16 ⟨515, 523, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_50 :
    b6r4c_00b_evBoxOk 16 ⟨523, 531, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_51 :
    b6r4c_00b_evBoxOk 16 ⟨531, 539, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_52 :
    b6r4c_00b_evBoxOk 16 ⟨539, 547, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_53 :
    b6r4c_00b_evBoxOk 16 ⟨547, 555, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_54 :
    b6r4c_00b_evBoxOk 16 ⟨555, 563, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_55 :
    b6r4c_00b_evBoxOk 16 ⟨563, 571, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_56 :
    b6r4c_00b_evBoxOk 16 ⟨571, 579, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_57 :
    b6r4c_00b_evBoxOk 16 ⟨579, 587, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_58 :
    b6r4c_00b_evBoxOk 16 ⟨587, 595, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_59 :
    b6r4c_00b_evBoxOk 16 ⟨595, 603, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_60 :
    b6r4c_00b_evBoxOk 16 ⟨603, 611, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_61 :
    b6r4c_00b_evBoxOk 16 ⟨611, 619, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_62 :
    b6r4c_00b_evBoxOk 16 ⟨619, 627, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_63 :
    b6r4c_00b_evBoxOk 16 ⟨627, 635, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_64 :
    b6r4c_00b_evBoxOk 16 ⟨635, 651, 16, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_65 :
    b6r4c_00b_evBoxOk 16 ⟨651, 667, 16, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_66 :
    b6r4c_00b_evBoxOk 16 ⟨667, 683, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_67 :
    b6r4c_00b_evBoxOk 16 ⟨683, 699, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_68 :
    b6r4c_00b_evBoxOk 16 ⟨699, 715, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_69 :
    b6r4c_00b_evBoxOk 16 ⟨715, 731, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_70 :
    b6r4c_00b_evBoxOk 16 ⟨731, 747, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r4c_00b_ev16_71 :
    b6r4c_00b_evBoxOk 16 ⟨747, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b6r4c_00b_ev16_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_00b_m11 b6r4c_00b_m12 b6r4c_00b_m22
      b6r4c_00b_m11Col b6r4c_00b_m12Col b6r4c_00b_m22Col
      b6r4c_00b_hsI b6r4c_00b_hσI b6r4c_00b_heI
      16 48 1 17 1 b6r4c_00b_ev16_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r4c_00b_ev16_71 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
