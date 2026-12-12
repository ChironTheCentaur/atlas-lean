/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B02baCore

/-!
# Mixed Odd Chunk 8 for `[0.517,0.5184]x[1.275,1.2765]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b3b_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_02ba_od8_0 :
    b3b_02ba_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_1 :
    b3b_02ba_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_2 :
    b3b_02ba_odBoxOk 8
      ⟨74, 75, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_3 :
    b3b_02ba_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_4 :
    b3b_02ba_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_5 :
    b3b_02ba_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_6 :
    b3b_02ba_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_7 :
    b3b_02ba_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_8 :
    b3b_02ba_odBoxOk 8
      ⟨155, 156, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_9 :
    b3b_02ba_odBoxOk 8
      ⟨156, 157, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_10 :
    b3b_02ba_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_11 :
    b3b_02ba_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_12 :
    b3b_02ba_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_13 :
    b3b_02ba_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_14 :
    b3b_02ba_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_15 :
    b3b_02ba_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_16 :
    b3b_02ba_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_17 :
    b3b_02ba_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_18 :
    b3b_02ba_odBoxOk 8
      ⟨322, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_19 :
    b3b_02ba_odBoxOk 8
      ⟨323, 325, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_20 :
    b3b_02ba_odBoxOk 8
      ⟨325, 327, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_21 :
    b3b_02ba_odBoxOk 8
      ⟨327, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_22 :
    b3b_02ba_odBoxOk 8
      ⟨329, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_23 :
    b3b_02ba_odBoxOk 8
      ⟨331, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_24 :
    b3b_02ba_odBoxOk 8
      ⟨333, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_25 :
    b3b_02ba_odBoxOk 8
      ⟨335, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_26 :
    b3b_02ba_odBoxOk 8
      ⟨337, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_27 :
    b3b_02ba_odBoxOk 8
      ⟨339, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_28 :
    b3b_02ba_odBoxOk 8
      ⟨343, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_29 :
    b3b_02ba_odBoxOk 8
      ⟨347, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_30 :
    b3b_02ba_odBoxOk 8
      ⟨351, 355, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_31 :
    b3b_02ba_odBoxOk 8
      ⟨355, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_32 :
    b3b_02ba_odBoxOk 8
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_33 :
    b3b_02ba_odBoxOk 8
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_34 :
    b3b_02ba_odBoxOk 8
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_35 :
    b3b_02ba_odBoxOk 8
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_36 :
    b3b_02ba_odBoxOk 8
      ⟨375, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_37 :
    b3b_02ba_odBoxOk 8
      ⟨379, 387, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_38 :
    b3b_02ba_odBoxOk 8
      ⟨387, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_39 :
    b3b_02ba_odBoxOk 8
      ⟨395, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_40 :
    b3b_02ba_odBoxOk 8
      ⟨403, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_41 :
    b3b_02ba_odBoxOk 8
      ⟨411, 419, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_42 :
    b3b_02ba_odBoxOk 8
      ⟨419, 427, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_43 :
    b3b_02ba_odBoxOk 8
      ⟨427, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_44 :
    b3b_02ba_odBoxOk 8
      ⟨435, 443, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_45 :
    b3b_02ba_odBoxOk 8
      ⟨443, 451, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_46 :
    b3b_02ba_odBoxOk 8
      ⟨451, 467, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_47 :
    b3b_02ba_odBoxOk 8
      ⟨467, 483, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_48 :
    b3b_02ba_odBoxOk 8
      ⟨483, 499, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_49 :
    b3b_02ba_odBoxOk 8
      ⟨499, 515, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_50 :
    b3b_02ba_odBoxOk 8
      ⟨515, 531, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_51 :
    b3b_02ba_odBoxOk 8
      ⟨531, 547, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_52 :
    b3b_02ba_odBoxOk 8
      ⟨547, 563, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_53 :
    b3b_02ba_odBoxOk 8
      ⟨563, 579, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_54 :
    b3b_02ba_odBoxOk 8
      ⟨579, 611, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_55 :
    b3b_02ba_odBoxOk 8
      ⟨611, 643, 32, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_56 :
    b3b_02ba_odBoxOk 8
      ⟨643, 675, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_57 :
    b3b_02ba_odBoxOk 8
      ⟨675, 707, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_58 :
    b3b_02ba_odBoxOk 8
      ⟨707, 739, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_59 :
    b3b_02ba_odBoxOk 8
      ⟨739, 771, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_60 :
    b3b_02ba_odBoxOk 8
      ⟨771, 803, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_61 :
    b3b_02ba_odBoxOk 8
      ⟨803, 867, 32, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_62 :
    b3b_02ba_odBoxOk 8
      ⟨867, 931, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_63 :
    b3b_02ba_odBoxOk 8
      ⟨931, 995, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_64 :
    b3b_02ba_odBoxOk 8
      ⟨995, 1059, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_65 :
    b3b_02ba_odBoxOk 8
      ⟨1059, 1123, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_66 :
    b3b_02ba_odBoxOk 8
      ⟨1123, 1187, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_67 :
    b3b_02ba_odBoxOk 8
      ⟨1187, 1251, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_68 :
    b3b_02ba_odBoxOk 8
      ⟨1251, 1315, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_69 :
    b3b_02ba_odBoxOk 8
      ⟨1315, 1443, 32, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od8_70 :
    b3b_02ba_odBoxOk 8
      ⟨1443, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3b_02ba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_02ba_pPos b3b_02ba_pNeg b3b_02ba_pPosCol b3b_02ba_pNegCol
      5170 5184 12750 12765 10000 8
      48 1 9 1 b3b_02ba_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od8_70 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
