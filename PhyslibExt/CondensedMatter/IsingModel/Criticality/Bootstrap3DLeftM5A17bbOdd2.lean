/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A17bbCore

/-!
# Mixed Odd Chunk 2 for `[0.5105,0.512]x[1.2375,1.24]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m5a_17bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_17bb_od3_0 :
    m5a_17bb_odBoxOk 3
      ⟨128, 129, 32, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_1 :
    m5a_17bb_odBoxOk 3
      ⟨129, 131, 32, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_2 :
    m5a_17bb_odBoxOk 3
      ⟨131, 133, 32, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_3 :
    m5a_17bb_odBoxOk 3
      ⟨133, 135, 32, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_4 :
    m5a_17bb_odBoxOk 3
      ⟨135, 137, 32, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_5 :
    m5a_17bb_odBoxOk 3
      ⟨137, 139, 32, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_6 :
    m5a_17bb_odBoxOk 3
      ⟨139, 141, 32, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_7 :
    m5a_17bb_odBoxOk 3
      ⟨141, 143, 32, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_8 :
    m5a_17bb_odBoxOk 3
      ⟨143, 145, 32, 36, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_9 :
    m5a_17bb_odBoxOk 3
      ⟨145, 146, 32, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_10 :
    m5a_17bb_odBoxOk 3
      ⟨292, 293, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_11 :
    m5a_17bb_odBoxOk 3
      ⟨293, 294, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_12 :
    m5a_17bb_odBoxOk 3
      ⟨294, 295, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_13 :
    m5a_17bb_odBoxOk 3
      ⟨295, 296, 64, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_14 :
    m5a_17bb_odBoxOk 3
      ⟨296, 297, 64, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_15 :
    m5a_17bb_odBoxOk 3
      ⟨297, 298, 64, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_16 :
    m5a_17bb_odBoxOk 3
      ⟨298, 299, 64, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_17 :
    m5a_17bb_odBoxOk 3
      ⟨299, 300, 64, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_18 :
    m5a_17bb_odBoxOk 3
      ⟨300, 301, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_19 :
    m5a_17bb_odBoxOk 3
      ⟨301, 303, 64, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_20 :
    m5a_17bb_odBoxOk 3
      ⟨303, 305, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_21 :
    m5a_17bb_odBoxOk 3
      ⟨305, 307, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_22 :
    m5a_17bb_odBoxOk 3
      ⟨307, 309, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_23 :
    m5a_17bb_odBoxOk 3
      ⟨309, 311, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_24 :
    m5a_17bb_odBoxOk 3
      ⟨311, 315, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_25 :
    m5a_17bb_odBoxOk 3
      ⟨315, 319, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_26 :
    m5a_17bb_odBoxOk 3
      ⟨319, 323, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_27 :
    m5a_17bb_odBoxOk 3
      ⟨323, 327, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_28 :
    m5a_17bb_odBoxOk 3
      ⟨327, 331, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_29 :
    m5a_17bb_odBoxOk 3
      ⟨331, 339, 64, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_30 :
    m5a_17bb_odBoxOk 3
      ⟨339, 347, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_31 :
    m5a_17bb_odBoxOk 3
      ⟨347, 355, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_32 :
    m5a_17bb_odBoxOk 3
      ⟨355, 363, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_33 :
    m5a_17bb_odBoxOk 3
      ⟨363, 371, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_34 :
    m5a_17bb_odBoxOk 3
      ⟨371, 379, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_35 :
    m5a_17bb_odBoxOk 3
      ⟨379, 387, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_36 :
    m5a_17bb_odBoxOk 3
      ⟨387, 395, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_37 :
    m5a_17bb_odBoxOk 3
      ⟨395, 403, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_38 :
    m5a_17bb_odBoxOk 3
      ⟨403, 419, 64, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_39 :
    m5a_17bb_odBoxOk 3
      ⟨419, 435, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_40 :
    m5a_17bb_odBoxOk 3
      ⟨435, 451, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_41 :
    m5a_17bb_odBoxOk 3
      ⟨451, 467, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_42 :
    m5a_17bb_odBoxOk 3
      ⟨467, 483, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_43 :
    m5a_17bb_odBoxOk 3
      ⟨483, 499, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_44 :
    m5a_17bb_odBoxOk 3
      ⟨499, 515, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_45 :
    m5a_17bb_odBoxOk 3
      ⟨515, 531, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_46 :
    m5a_17bb_odBoxOk 3
      ⟨531, 547, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_47 :
    m5a_17bb_odBoxOk 3
      ⟨547, 563, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_48 :
    m5a_17bb_odBoxOk 3
      ⟨563, 579, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_49 :
    m5a_17bb_odBoxOk 3
      ⟨579, 595, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_50 :
    m5a_17bb_odBoxOk 3
      ⟨595, 611, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_51 :
    m5a_17bb_odBoxOk 3
      ⟨611, 643, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_52 :
    m5a_17bb_odBoxOk 3
      ⟨643, 675, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_53 :
    m5a_17bb_odBoxOk 3
      ⟨675, 707, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_54 :
    m5a_17bb_odBoxOk 3
      ⟨707, 739, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_55 :
    m5a_17bb_odBoxOk 3
      ⟨739, 771, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_56 :
    m5a_17bb_odBoxOk 3
      ⟨771, 835, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_57 :
    m5a_17bb_odBoxOk 3
      ⟨835, 899, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_58 :
    m5a_17bb_odBoxOk 3
      ⟨899, 963, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_59 :
    m5a_17bb_odBoxOk 3
      ⟨963, 1027, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_60 :
    m5a_17bb_odBoxOk 3
      ⟨1027, 1091, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_61 :
    m5a_17bb_odBoxOk 3
      ⟨1091, 1155, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_62 :
    m5a_17bb_odBoxOk 3
      ⟨1155, 1283, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_63 :
    m5a_17bb_odBoxOk 3
      ⟨1283, 1411, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_64 :
    m5a_17bb_odBoxOk 3
      ⟨1411, 1539, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_65 :
    m5a_17bb_odBoxOk 3
      ⟨1539, 1667, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_66 :
    m5a_17bb_odBoxOk 3
      ⟨1667, 1795, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_67 :
    m5a_17bb_odBoxOk 3
      ⟨1795, 1923, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_68 :
    m5a_17bb_odBoxOk 3
      ⟨1923, 2179, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_69 :
    m5a_17bb_odBoxOk 3
      ⟨2179, 2435, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17bb_od3_70 :
    m5a_17bb_odBoxOk 3
      ⟨2435, 2560, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_17bb_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17bb_pPos m5a_17bb_pNeg m5a_17bb_pPosCol m5a_17bb_pNegCol
      1021 1024 2475 2480 2000 3
      40 1 4 1 m5a_17bb_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_od3_70 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
