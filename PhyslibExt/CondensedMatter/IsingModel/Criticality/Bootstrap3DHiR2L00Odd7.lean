/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Odd Chunk 7 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_od7_0 :
    hr2l_00_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_1 :
    hr2l_00_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_2 :
    hr2l_00_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_3 :
    hr2l_00_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_4 :
    hr2l_00_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_5 :
    hr2l_00_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_6 :
    hr2l_00_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_7 :
    hr2l_00_odBoxOk 7
      ⟨136, 137, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_8 :
    hr2l_00_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_9 :
    hr2l_00_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_10 :
    hr2l_00_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_11 :
    hr2l_00_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_12 :
    hr2l_00_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_13 :
    hr2l_00_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_14 :
    hr2l_00_odBoxOk 7
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_15 :
    hr2l_00_odBoxOk 7
      ⟨281, 282, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_16 :
    hr2l_00_odBoxOk 7
      ⟨282, 283, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_17 :
    hr2l_00_odBoxOk 7
      ⟨283, 284, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_18 :
    hr2l_00_odBoxOk 7
      ⟨284, 285, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_19 :
    hr2l_00_odBoxOk 7
      ⟨285, 286, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_20 :
    hr2l_00_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_21 :
    hr2l_00_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_22 :
    hr2l_00_odBoxOk 7
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_23 :
    hr2l_00_odBoxOk 7
      ⟨289, 291, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_24 :
    hr2l_00_odBoxOk 7
      ⟨291, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_25 :
    hr2l_00_odBoxOk 7
      ⟨293, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_26 :
    hr2l_00_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_27 :
    hr2l_00_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_28 :
    hr2l_00_odBoxOk 7
      ⟨299, 303, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_29 :
    hr2l_00_odBoxOk 7
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_30 :
    hr2l_00_odBoxOk 7
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_31 :
    hr2l_00_odBoxOk 7
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_32 :
    hr2l_00_odBoxOk 7
      ⟨315, 319, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_33 :
    hr2l_00_odBoxOk 7
      ⟨319, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_34 :
    hr2l_00_odBoxOk 7
      ⟨323, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_35 :
    hr2l_00_odBoxOk 7
      ⟨331, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_36 :
    hr2l_00_odBoxOk 7
      ⟨339, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_37 :
    hr2l_00_odBoxOk 7
      ⟨347, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_38 :
    hr2l_00_odBoxOk 7
      ⟨355, 363, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_39 :
    hr2l_00_odBoxOk 7
      ⟨363, 371, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_40 :
    hr2l_00_odBoxOk 7
      ⟨371, 379, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_41 :
    hr2l_00_odBoxOk 7
      ⟨379, 395, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_42 :
    hr2l_00_odBoxOk 7
      ⟨395, 411, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_43 :
    hr2l_00_odBoxOk 7
      ⟨411, 427, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_44 :
    hr2l_00_odBoxOk 7
      ⟨427, 443, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_45 :
    hr2l_00_odBoxOk 7
      ⟨443, 459, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_46 :
    hr2l_00_odBoxOk 7
      ⟨459, 475, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_47 :
    hr2l_00_odBoxOk 7
      ⟨475, 491, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_48 :
    hr2l_00_odBoxOk 7
      ⟨491, 507, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_49 :
    hr2l_00_odBoxOk 7
      ⟨507, 523, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_50 :
    hr2l_00_odBoxOk 7
      ⟨523, 555, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_51 :
    hr2l_00_odBoxOk 7
      ⟨555, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_52 :
    hr2l_00_odBoxOk 7
      ⟨587, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_53 :
    hr2l_00_odBoxOk 7
      ⟨619, 651, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_54 :
    hr2l_00_odBoxOk 7
      ⟨651, 683, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_55 :
    hr2l_00_odBoxOk 7
      ⟨683, 715, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_56 :
    hr2l_00_odBoxOk 7
      ⟨715, 747, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_57 :
    hr2l_00_odBoxOk 7
      ⟨747, 779, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_58 :
    hr2l_00_odBoxOk 7
      ⟨779, 811, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_59 :
    hr2l_00_odBoxOk 7
      ⟨811, 843, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_60 :
    hr2l_00_odBoxOk 7
      ⟨843, 907, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_61 :
    hr2l_00_odBoxOk 7
      ⟨907, 971, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_62 :
    hr2l_00_odBoxOk 7
      ⟨971, 1035, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_63 :
    hr2l_00_odBoxOk 7
      ⟨1035, 1099, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_64 :
    hr2l_00_odBoxOk 7
      ⟨1099, 1163, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_65 :
    hr2l_00_odBoxOk 7
      ⟨1163, 1227, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_66 :
    hr2l_00_odBoxOk 7
      ⟨1227, 1291, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_67 :
    hr2l_00_odBoxOk 7
      ⟨1291, 1355, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_68 :
    hr2l_00_odBoxOk 7
      ⟨1355, 1419, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od7_69 :
    hr2l_00_odBoxOk 7
      ⟨1419, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem hr2l_00_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 7
      48 1 8 1 hr2l_00_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od7_69 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
