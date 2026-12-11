/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Core

/-!
# Mixed Odd Chunk 7 for `[0.51425,0.5145]x[1.368,1.3695]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `hr1l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr1l_00_od7_0 :
    hr1l_00_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_1 :
    hr1l_00_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_2 :
    hr1l_00_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_3 :
    hr1l_00_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_4 :
    hr1l_00_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_5 :
    hr1l_00_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_6 :
    hr1l_00_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_7 :
    hr1l_00_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_8 :
    hr1l_00_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_9 :
    hr1l_00_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_10 :
    hr1l_00_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_11 :
    hr1l_00_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_12 :
    hr1l_00_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_13 :
    hr1l_00_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_14 :
    hr1l_00_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_15 :
    hr1l_00_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_16 :
    hr1l_00_odBoxOk 7
      ⟨281, 282, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_17 :
    hr1l_00_odBoxOk 7
      ⟨564, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_18 :
    hr1l_00_odBoxOk 7
      ⟨565, 566, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_19 :
    hr1l_00_odBoxOk 7
      ⟨566, 567, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_20 :
    hr1l_00_odBoxOk 7
      ⟨567, 568, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_21 :
    hr1l_00_odBoxOk 7
      ⟨284, 285, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_22 :
    hr1l_00_odBoxOk 7
      ⟨285, 286, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_23 :
    hr1l_00_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_24 :
    hr1l_00_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_25 :
    hr1l_00_odBoxOk 7
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_26 :
    hr1l_00_odBoxOk 7
      ⟨289, 291, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_27 :
    hr1l_00_odBoxOk 7
      ⟨291, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_28 :
    hr1l_00_odBoxOk 7
      ⟨293, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_29 :
    hr1l_00_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_30 :
    hr1l_00_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_31 :
    hr1l_00_odBoxOk 7
      ⟨299, 303, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_32 :
    hr1l_00_odBoxOk 7
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_33 :
    hr1l_00_odBoxOk 7
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_34 :
    hr1l_00_odBoxOk 7
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_35 :
    hr1l_00_odBoxOk 7
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_36 :
    hr1l_00_odBoxOk 7
      ⟨319, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_37 :
    hr1l_00_odBoxOk 7
      ⟨323, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_38 :
    hr1l_00_odBoxOk 7
      ⟨331, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_39 :
    hr1l_00_odBoxOk 7
      ⟨339, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_40 :
    hr1l_00_odBoxOk 7
      ⟨347, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_41 :
    hr1l_00_odBoxOk 7
      ⟨355, 363, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_42 :
    hr1l_00_odBoxOk 7
      ⟨363, 371, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_43 :
    hr1l_00_odBoxOk 7
      ⟨371, 379, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_44 :
    hr1l_00_odBoxOk 7
      ⟨379, 395, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_45 :
    hr1l_00_odBoxOk 7
      ⟨395, 411, 32, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_46 :
    hr1l_00_odBoxOk 7
      ⟨411, 427, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_47 :
    hr1l_00_odBoxOk 7
      ⟨427, 443, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_48 :
    hr1l_00_odBoxOk 7
      ⟨443, 459, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_49 :
    hr1l_00_odBoxOk 7
      ⟨459, 475, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_50 :
    hr1l_00_odBoxOk 7
      ⟨475, 491, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_51 :
    hr1l_00_odBoxOk 7
      ⟨491, 507, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_52 :
    hr1l_00_odBoxOk 7
      ⟨507, 539, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_53 :
    hr1l_00_odBoxOk 7
      ⟨539, 571, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_54 :
    hr1l_00_odBoxOk 7
      ⟨571, 603, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_55 :
    hr1l_00_odBoxOk 7
      ⟨603, 635, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_56 :
    hr1l_00_odBoxOk 7
      ⟨635, 667, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_57 :
    hr1l_00_odBoxOk 7
      ⟨667, 699, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_58 :
    hr1l_00_odBoxOk 7
      ⟨699, 731, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_59 :
    hr1l_00_odBoxOk 7
      ⟨731, 763, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_60 :
    hr1l_00_odBoxOk 7
      ⟨763, 795, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_61 :
    hr1l_00_odBoxOk 7
      ⟨795, 827, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_62 :
    hr1l_00_odBoxOk 7
      ⟨827, 891, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_63 :
    hr1l_00_odBoxOk 7
      ⟨891, 955, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_64 :
    hr1l_00_odBoxOk 7
      ⟨955, 1019, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_65 :
    hr1l_00_odBoxOk 7
      ⟨1019, 1083, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_66 :
    hr1l_00_odBoxOk 7
      ⟨1083, 1147, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_67 :
    hr1l_00_odBoxOk 7
      ⟨1147, 1211, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_68 :
    hr1l_00_odBoxOk 7
      ⟨1211, 1275, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_69 :
    hr1l_00_odBoxOk 7
      ⟨1275, 1339, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_70 :
    hr1l_00_odBoxOk 7
      ⟨1339, 1403, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_71 :
    hr1l_00_odBoxOk 7
      ⟨1403, 1531, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od7_72 :
    hr1l_00_odBoxOk 7
      ⟨1531, 1536, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem hr1l_00_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 7
      48 1 8 1 hr1l_00_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od7_72 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
