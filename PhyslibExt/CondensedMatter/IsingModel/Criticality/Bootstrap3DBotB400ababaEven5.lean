/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababaCore

/-!
# Mixed Even Chunk 5 for `[0.51805,0.5184]x[1.32,1.320625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `b4_00ababa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababa_ev10_0 :
    b4_00ababa_evBoxOk 10 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_1 :
    b4_00ababa_evBoxOk 10 ⟨177, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_2 :
    b4_00ababa_evBoxOk 10 ⟨179, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_3 :
    b4_00ababa_evBoxOk 10 ⟨181, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_4 :
    b4_00ababa_evBoxOk 10 ⟨183, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_5 :
    b4_00ababa_evBoxOk 10 ⟨185, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_6 :
    b4_00ababa_evBoxOk 10 ⟨187, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_7 :
    b4_00ababa_evBoxOk 10 ⟨189, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_8 :
    b4_00ababa_evBoxOk 10 ⟨191, 193, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_9 :
    b4_00ababa_evBoxOk 10 ⟨193, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_10 :
    b4_00ababa_evBoxOk 10 ⟨195, 197, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_11 :
    b4_00ababa_evBoxOk 10 ⟨197, 199, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_12 :
    b4_00ababa_evBoxOk 10 ⟨199, 203, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_13 :
    b4_00ababa_evBoxOk 10 ⟨203, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_14 :
    b4_00ababa_evBoxOk 10 ⟨207, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_15 :
    b4_00ababa_evBoxOk 10 ⟨211, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_16 :
    b4_00ababa_evBoxOk 10 ⟨215, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_17 :
    b4_00ababa_evBoxOk 10 ⟨219, 223, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_18 :
    b4_00ababa_evBoxOk 10 ⟨223, 227, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_19 :
    b4_00ababa_evBoxOk 10 ⟨227, 231, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_20 :
    b4_00ababa_evBoxOk 10 ⟨231, 235, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_21 :
    b4_00ababa_evBoxOk 10 ⟨235, 239, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_22 :
    b4_00ababa_evBoxOk 10 ⟨239, 243, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_23 :
    b4_00ababa_evBoxOk 10 ⟨243, 247, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_24 :
    b4_00ababa_evBoxOk 10 ⟨247, 251, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_25 :
    b4_00ababa_evBoxOk 10 ⟨251, 255, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_26 :
    b4_00ababa_evBoxOk 10 ⟨255, 259, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_27 :
    b4_00ababa_evBoxOk 10 ⟨259, 263, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_28 :
    b4_00ababa_evBoxOk 10 ⟨263, 267, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_29 :
    b4_00ababa_evBoxOk 10 ⟨267, 271, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_30 :
    b4_00ababa_evBoxOk 10 ⟨271, 275, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_31 :
    b4_00ababa_evBoxOk 10 ⟨275, 279, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_32 :
    b4_00ababa_evBoxOk 10 ⟨279, 283, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_33 :
    b4_00ababa_evBoxOk 10 ⟨283, 287, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_34 :
    b4_00ababa_evBoxOk 10 ⟨287, 291, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_35 :
    b4_00ababa_evBoxOk 10 ⟨291, 299, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_36 :
    b4_00ababa_evBoxOk 10 ⟨299, 307, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_37 :
    b4_00ababa_evBoxOk 10 ⟨307, 315, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_38 :
    b4_00ababa_evBoxOk 10 ⟨315, 323, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_39 :
    b4_00ababa_evBoxOk 10 ⟨323, 331, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_40 :
    b4_00ababa_evBoxOk 10 ⟨331, 339, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_41 :
    b4_00ababa_evBoxOk 10 ⟨339, 347, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_42 :
    b4_00ababa_evBoxOk 10 ⟨347, 355, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_43 :
    b4_00ababa_evBoxOk 10 ⟨355, 363, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_44 :
    b4_00ababa_evBoxOk 10 ⟨363, 371, 16, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_45 :
    b4_00ababa_evBoxOk 10 ⟨371, 379, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_46 :
    b4_00ababa_evBoxOk 10 ⟨379, 387, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_47 :
    b4_00ababa_evBoxOk 10 ⟨387, 395, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_48 :
    b4_00ababa_evBoxOk 10 ⟨395, 403, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_49 :
    b4_00ababa_evBoxOk 10 ⟨403, 411, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_50 :
    b4_00ababa_evBoxOk 10 ⟨411, 419, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_51 :
    b4_00ababa_evBoxOk 10 ⟨419, 435, 16, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_52 :
    b4_00ababa_evBoxOk 10 ⟨435, 451, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_53 :
    b4_00ababa_evBoxOk 10 ⟨451, 467, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_54 :
    b4_00ababa_evBoxOk 10 ⟨467, 483, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_55 :
    b4_00ababa_evBoxOk 10 ⟨483, 499, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_56 :
    b4_00ababa_evBoxOk 10 ⟨499, 515, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_57 :
    b4_00ababa_evBoxOk 10 ⟨515, 531, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_58 :
    b4_00ababa_evBoxOk 10 ⟨531, 547, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_59 :
    b4_00ababa_evBoxOk 10 ⟨547, 563, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_60 :
    b4_00ababa_evBoxOk 10 ⟨563, 579, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_61 :
    b4_00ababa_evBoxOk 10 ⟨579, 595, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_62 :
    b4_00ababa_evBoxOk 10 ⟨595, 611, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_63 :
    b4_00ababa_evBoxOk 10 ⟨611, 627, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_64 :
    b4_00ababa_evBoxOk 10 ⟨627, 643, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_65 :
    b4_00ababa_evBoxOk 10 ⟨643, 659, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_66 :
    b4_00ababa_evBoxOk 10 ⟨659, 691, 16, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_67 :
    b4_00ababa_evBoxOk 10 ⟨691, 723, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_68 :
    b4_00ababa_evBoxOk 10 ⟨1446, 1491, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_00ababa_ev10_69 :
    b4_00ababa_evBoxOk 10 ⟨1491, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
theorem b4_00ababa_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababa_m11 b4_00ababa_m12 b4_00ababa_m22
      b4_00ababa_m11Col b4_00ababa_m12Col b4_00ababa_m22Col
      b4_00ababa_hsI b4_00ababa_hσI b4_00ababa_heI
      10 48 1 11 1 b4_00ababa_ev10_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_00ababa_ev10_69 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
