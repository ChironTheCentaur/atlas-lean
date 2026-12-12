/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A17baCore

/-!
# Mixed Odd Chunk 2 for `[0.5105,0.512]x[1.235,1.2375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m5a_17ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_17ba_od3_0 :
    m5a_17ba_odBoxOk 3
      ⟨128, 129, 32, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_1 :
    m5a_17ba_odBoxOk 3
      ⟨129, 131, 32, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_2 :
    m5a_17ba_odBoxOk 3
      ⟨131, 133, 32, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_3 :
    m5a_17ba_odBoxOk 3
      ⟨133, 135, 32, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_4 :
    m5a_17ba_odBoxOk 3
      ⟨135, 137, 32, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_5 :
    m5a_17ba_odBoxOk 3
      ⟨137, 139, 32, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_6 :
    m5a_17ba_odBoxOk 3
      ⟨139, 141, 32, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_7 :
    m5a_17ba_odBoxOk 3
      ⟨141, 143, 32, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_8 :
    m5a_17ba_odBoxOk 3
      ⟨143, 145, 32, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_9 :
    m5a_17ba_odBoxOk 3
      ⟨145, 146, 32, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_10 :
    m5a_17ba_odBoxOk 3
      ⟨146, 147, 32, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_11 :
    m5a_17ba_odBoxOk 3
      ⟨147, 148, 32, 36, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_12 :
    m5a_17ba_odBoxOk 3
      ⟨296, 297, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_13 :
    m5a_17ba_odBoxOk 3
      ⟨297, 299, 64, 36, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_14 :
    m5a_17ba_odBoxOk 3
      ⟨299, 301, 64, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_15 :
    m5a_17ba_odBoxOk 3
      ⟨301, 303, 64, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_16 :
    m5a_17ba_odBoxOk 3
      ⟨303, 305, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_17 :
    m5a_17ba_odBoxOk 3
      ⟨305, 307, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_18 :
    m5a_17ba_odBoxOk 3
      ⟨307, 309, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_19 :
    m5a_17ba_odBoxOk 3
      ⟨309, 313, 64, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_20 :
    m5a_17ba_odBoxOk 3
      ⟨313, 317, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_21 :
    m5a_17ba_odBoxOk 3
      ⟨317, 321, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_22 :
    m5a_17ba_odBoxOk 3
      ⟨321, 325, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_23 :
    m5a_17ba_odBoxOk 3
      ⟨325, 329, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_24 :
    m5a_17ba_odBoxOk 3
      ⟨329, 337, 64, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_25 :
    m5a_17ba_odBoxOk 3
      ⟨337, 345, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_26 :
    m5a_17ba_odBoxOk 3
      ⟨345, 353, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_27 :
    m5a_17ba_odBoxOk 3
      ⟨353, 361, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_28 :
    m5a_17ba_odBoxOk 3
      ⟨361, 369, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_29 :
    m5a_17ba_odBoxOk 3
      ⟨369, 377, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_30 :
    m5a_17ba_odBoxOk 3
      ⟨377, 385, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_31 :
    m5a_17ba_odBoxOk 3
      ⟨385, 393, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_32 :
    m5a_17ba_odBoxOk 3
      ⟨393, 401, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_33 :
    m5a_17ba_odBoxOk 3
      ⟨401, 409, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_34 :
    m5a_17ba_odBoxOk 3
      ⟨409, 425, 64, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_35 :
    m5a_17ba_odBoxOk 3
      ⟨425, 441, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_36 :
    m5a_17ba_odBoxOk 3
      ⟨441, 457, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_37 :
    m5a_17ba_odBoxOk 3
      ⟨457, 473, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_38 :
    m5a_17ba_odBoxOk 3
      ⟨473, 489, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_39 :
    m5a_17ba_odBoxOk 3
      ⟨489, 505, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_40 :
    m5a_17ba_odBoxOk 3
      ⟨505, 521, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_41 :
    m5a_17ba_odBoxOk 3
      ⟨521, 537, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_42 :
    m5a_17ba_odBoxOk 3
      ⟨537, 553, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_43 :
    m5a_17ba_odBoxOk 3
      ⟨553, 569, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_44 :
    m5a_17ba_odBoxOk 3
      ⟨569, 585, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_45 :
    m5a_17ba_odBoxOk 3
      ⟨585, 601, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_46 :
    m5a_17ba_odBoxOk 3
      ⟨601, 633, 64, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_47 :
    m5a_17ba_odBoxOk 3
      ⟨633, 665, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_48 :
    m5a_17ba_odBoxOk 3
      ⟨665, 697, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_49 :
    m5a_17ba_odBoxOk 3
      ⟨697, 729, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_50 :
    m5a_17ba_odBoxOk 3
      ⟨729, 761, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_51 :
    m5a_17ba_odBoxOk 3
      ⟨761, 825, 64, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_52 :
    m5a_17ba_odBoxOk 3
      ⟨825, 889, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_53 :
    m5a_17ba_odBoxOk 3
      ⟨889, 953, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_54 :
    m5a_17ba_odBoxOk 3
      ⟨953, 1017, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_55 :
    m5a_17ba_odBoxOk 3
      ⟨1017, 1081, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_56 :
    m5a_17ba_odBoxOk 3
      ⟨1081, 1145, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_57 :
    m5a_17ba_odBoxOk 3
      ⟨1145, 1273, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_58 :
    m5a_17ba_odBoxOk 3
      ⟨1273, 1401, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_59 :
    m5a_17ba_odBoxOk 3
      ⟨1401, 1529, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_60 :
    m5a_17ba_odBoxOk 3
      ⟨1529, 1657, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_61 :
    m5a_17ba_odBoxOk 3
      ⟨1657, 1785, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_62 :
    m5a_17ba_odBoxOk 3
      ⟨1785, 1913, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_63 :
    m5a_17ba_odBoxOk 3
      ⟨1913, 2169, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_64 :
    m5a_17ba_odBoxOk 3
      ⟨2169, 2425, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_17ba_od3_65 :
    m5a_17ba_odBoxOk 3
      ⟨2425, 2560, 64, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem m5a_17ba_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17ba_pPos m5a_17ba_pNeg m5a_17ba_pPosCol m5a_17ba_pNegCol
      1021 1024 2470 2475 2000 3
      40 1 4 1 m5a_17ba_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_17ba_od3_65 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
