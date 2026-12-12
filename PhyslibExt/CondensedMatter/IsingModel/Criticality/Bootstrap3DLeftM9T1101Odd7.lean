/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1101Core

/-!
# Mixed Odd Chunk 7 for `[0.515,0.516]x[1.4045,1.405]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t11_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t11_01_od7_0 :
    m9t11_01_odBoxOk 7
      ⟨128, 129, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_1 :
    m9t11_01_odBoxOk 7
      ⟨129, 130, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_2 :
    m9t11_01_odBoxOk 7
      ⟨130, 131, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_3 :
    m9t11_01_odBoxOk 7
      ⟨131, 132, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_4 :
    m9t11_01_odBoxOk 7
      ⟨132, 133, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_5 :
    m9t11_01_odBoxOk 7
      ⟨133, 134, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_6 :
    m9t11_01_odBoxOk 7
      ⟨134, 135, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_7 :
    m9t11_01_odBoxOk 7
      ⟨135, 136, 16, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_8 :
    m9t11_01_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_9 :
    m9t11_01_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_10 :
    m9t11_01_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_11 :
    m9t11_01_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_12 :
    m9t11_01_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_13 :
    m9t11_01_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_14 :
    m9t11_01_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_15 :
    m9t11_01_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_16 :
    m9t11_01_odBoxOk 7
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_17 :
    m9t11_01_odBoxOk 7
      ⟨281, 282, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_18 :
    m9t11_01_odBoxOk 7
      ⟨282, 283, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_19 :
    m9t11_01_odBoxOk 7
      ⟨283, 284, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_20 :
    m9t11_01_odBoxOk 7
      ⟨284, 285, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_21 :
    m9t11_01_odBoxOk 7
      ⟨285, 286, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_22 :
    m9t11_01_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_23 :
    m9t11_01_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_24 :
    m9t11_01_odBoxOk 7
      ⟨288, 289, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_25 :
    m9t11_01_odBoxOk 7
      ⟨289, 290, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_26 :
    m9t11_01_odBoxOk 7
      ⟨290, 291, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_27 :
    m9t11_01_odBoxOk 7
      ⟨291, 292, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_28 :
    m9t11_01_odBoxOk 7
      ⟨292, 293, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_29 :
    m9t11_01_odBoxOk 7
      ⟨293, 294, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_30 :
    m9t11_01_odBoxOk 7
      ⟨294, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_31 :
    m9t11_01_odBoxOk 7
      ⟨295, 297, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_32 :
    m9t11_01_odBoxOk 7
      ⟨297, 299, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_33 :
    m9t11_01_odBoxOk 7
      ⟨299, 301, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_34 :
    m9t11_01_odBoxOk 7
      ⟨301, 303, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_35 :
    m9t11_01_odBoxOk 7
      ⟨303, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_36 :
    m9t11_01_odBoxOk 7
      ⟨305, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_37 :
    m9t11_01_odBoxOk 7
      ⟨307, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_38 :
    m9t11_01_odBoxOk 7
      ⟨309, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_39 :
    m9t11_01_odBoxOk 7
      ⟨311, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_40 :
    m9t11_01_odBoxOk 7
      ⟨315, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_41 :
    m9t11_01_odBoxOk 7
      ⟨319, 323, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_42 :
    m9t11_01_odBoxOk 7
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_43 :
    m9t11_01_odBoxOk 7
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_44 :
    m9t11_01_odBoxOk 7
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_45 :
    m9t11_01_odBoxOk 7
      ⟨335, 339, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_46 :
    m9t11_01_odBoxOk 7
      ⟨339, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_47 :
    m9t11_01_odBoxOk 7
      ⟨347, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_48 :
    m9t11_01_odBoxOk 7
      ⟨355, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_49 :
    m9t11_01_odBoxOk 7
      ⟨363, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_50 :
    m9t11_01_odBoxOk 7
      ⟨371, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_51 :
    m9t11_01_odBoxOk 7
      ⟨379, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_52 :
    m9t11_01_odBoxOk 7
      ⟨387, 395, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_53 :
    m9t11_01_odBoxOk 7
      ⟨395, 403, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_54 :
    m9t11_01_odBoxOk 7
      ⟨403, 419, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_55 :
    m9t11_01_odBoxOk 7
      ⟨419, 435, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_56 :
    m9t11_01_odBoxOk 7
      ⟨435, 451, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_57 :
    m9t11_01_odBoxOk 7
      ⟨451, 467, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_58 :
    m9t11_01_odBoxOk 7
      ⟨467, 483, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_59 :
    m9t11_01_odBoxOk 7
      ⟨483, 499, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_60 :
    m9t11_01_odBoxOk 7
      ⟨499, 515, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_61 :
    m9t11_01_odBoxOk 7
      ⟨515, 547, 32, 32, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_62 :
    m9t11_01_odBoxOk 7
      ⟨547, 579, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_63 :
    m9t11_01_odBoxOk 7
      ⟨579, 611, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_64 :
    m9t11_01_odBoxOk 7
      ⟨611, 643, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_65 :
    m9t11_01_odBoxOk 7
      ⟨643, 675, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_66 :
    m9t11_01_odBoxOk 7
      ⟨675, 707, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_67 :
    m9t11_01_odBoxOk 7
      ⟨707, 739, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_68 :
    m9t11_01_odBoxOk 7
      ⟨739, 803, 32, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_69 :
    m9t11_01_odBoxOk 7
      ⟨803, 867, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_70 :
    m9t11_01_odBoxOk 7
      ⟨867, 931, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_71 :
    m9t11_01_odBoxOk 7
      ⟨931, 995, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_72 :
    m9t11_01_odBoxOk 7
      ⟨995, 1059, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_73 :
    m9t11_01_odBoxOk 7
      ⟨1059, 1123, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_74 :
    m9t11_01_odBoxOk 7
      ⟨1123, 1187, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_75 :
    m9t11_01_odBoxOk 7
      ⟨1187, 1251, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_76 :
    m9t11_01_odBoxOk 7
      ⟨1251, 1379, 32, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_77 :
    m9t11_01_odBoxOk 7
      ⟨1379, 1507, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_01_od7_78 :
    m9t11_01_odBoxOk 7
      ⟨1507, 1536, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t11_01_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_01_pPos m9t11_01_pNeg m9t11_01_pPosCol m9t11_01_pNegCol
      1030 1032 2809 2810 2000 7
      48 1 8 1 m9t11_01_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_01_od7_78 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
