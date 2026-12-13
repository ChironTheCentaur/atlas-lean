/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiA04aaCore

/-!
# Mixed Odd Chunk 7 for `[0.5135,0.51425]x[1.36125,1.363125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7bbha_04aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbha_04aa_od7_0 :
    m7bbha_04aa_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_1 :
    m7bbha_04aa_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_2 :
    m7bbha_04aa_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_3 :
    m7bbha_04aa_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_4 :
    m7bbha_04aa_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_5 :
    m7bbha_04aa_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_6 :
    m7bbha_04aa_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_7 :
    m7bbha_04aa_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_8 :
    m7bbha_04aa_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_9 :
    m7bbha_04aa_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_10 :
    m7bbha_04aa_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_11 :
    m7bbha_04aa_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_12 :
    m7bbha_04aa_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_13 :
    m7bbha_04aa_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_14 :
    m7bbha_04aa_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_15 :
    m7bbha_04aa_odBoxOk 7
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_16 :
    m7bbha_04aa_odBoxOk 7
      ⟨281, 282, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_17 :
    m7bbha_04aa_odBoxOk 7
      ⟨282, 283, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_18 :
    m7bbha_04aa_odBoxOk 7
      ⟨283, 284, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_19 :
    m7bbha_04aa_odBoxOk 7
      ⟨284, 285, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_20 :
    m7bbha_04aa_odBoxOk 7
      ⟨285, 286, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_21 :
    m7bbha_04aa_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_22 :
    m7bbha_04aa_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_23 :
    m7bbha_04aa_odBoxOk 7
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_24 :
    m7bbha_04aa_odBoxOk 7
      ⟨289, 291, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_25 :
    m7bbha_04aa_odBoxOk 7
      ⟨291, 293, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_26 :
    m7bbha_04aa_odBoxOk 7
      ⟨293, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_27 :
    m7bbha_04aa_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_28 :
    m7bbha_04aa_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_29 :
    m7bbha_04aa_odBoxOk 7
      ⟨299, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_30 :
    m7bbha_04aa_odBoxOk 7
      ⟨301, 305, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_31 :
    m7bbha_04aa_odBoxOk 7
      ⟨305, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_32 :
    m7bbha_04aa_odBoxOk 7
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_33 :
    m7bbha_04aa_odBoxOk 7
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_34 :
    m7bbha_04aa_odBoxOk 7
      ⟨317, 321, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_35 :
    m7bbha_04aa_odBoxOk 7
      ⟨321, 325, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_36 :
    m7bbha_04aa_odBoxOk 7
      ⟨325, 329, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_37 :
    m7bbha_04aa_odBoxOk 7
      ⟨329, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_38 :
    m7bbha_04aa_odBoxOk 7
      ⟨337, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_39 :
    m7bbha_04aa_odBoxOk 7
      ⟨345, 353, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_40 :
    m7bbha_04aa_odBoxOk 7
      ⟨353, 361, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_41 :
    m7bbha_04aa_odBoxOk 7
      ⟨361, 369, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_42 :
    m7bbha_04aa_odBoxOk 7
      ⟨369, 377, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_43 :
    m7bbha_04aa_odBoxOk 7
      ⟨377, 385, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_44 :
    m7bbha_04aa_odBoxOk 7
      ⟨385, 393, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_45 :
    m7bbha_04aa_odBoxOk 7
      ⟨393, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_46 :
    m7bbha_04aa_odBoxOk 7
      ⟨409, 425, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_47 :
    m7bbha_04aa_odBoxOk 7
      ⟨425, 441, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_48 :
    m7bbha_04aa_odBoxOk 7
      ⟨441, 457, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_49 :
    m7bbha_04aa_odBoxOk 7
      ⟨457, 473, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_50 :
    m7bbha_04aa_odBoxOk 7
      ⟨473, 489, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_51 :
    m7bbha_04aa_odBoxOk 7
      ⟨489, 505, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_52 :
    m7bbha_04aa_odBoxOk 7
      ⟨505, 521, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_53 :
    m7bbha_04aa_odBoxOk 7
      ⟨521, 537, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_54 :
    m7bbha_04aa_odBoxOk 7
      ⟨537, 553, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_55 :
    m7bbha_04aa_odBoxOk 7
      ⟨553, 585, 32, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_56 :
    m7bbha_04aa_odBoxOk 7
      ⟨585, 617, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_57 :
    m7bbha_04aa_odBoxOk 7
      ⟨617, 649, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_58 :
    m7bbha_04aa_odBoxOk 7
      ⟨649, 681, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_59 :
    m7bbha_04aa_odBoxOk 7
      ⟨681, 713, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_60 :
    m7bbha_04aa_odBoxOk 7
      ⟨713, 745, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_61 :
    m7bbha_04aa_odBoxOk 7
      ⟨745, 777, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_62 :
    m7bbha_04aa_odBoxOk 7
      ⟨777, 809, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_63 :
    m7bbha_04aa_odBoxOk 7
      ⟨809, 841, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_64 :
    m7bbha_04aa_odBoxOk 7
      ⟨841, 873, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_65 :
    m7bbha_04aa_odBoxOk 7
      ⟨873, 905, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_66 :
    m7bbha_04aa_odBoxOk 7
      ⟨905, 969, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_67 :
    m7bbha_04aa_odBoxOk 7
      ⟨969, 1033, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_68 :
    m7bbha_04aa_odBoxOk 7
      ⟨1033, 1097, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_69 :
    m7bbha_04aa_odBoxOk 7
      ⟨1097, 1161, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_70 :
    m7bbha_04aa_odBoxOk 7
      ⟨1161, 1225, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_71 :
    m7bbha_04aa_odBoxOk 7
      ⟨1225, 1289, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_72 :
    m7bbha_04aa_odBoxOk 7
      ⟨1289, 1353, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_73 :
    m7bbha_04aa_odBoxOk 7
      ⟨1353, 1417, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_74 :
    m7bbha_04aa_odBoxOk 7
      ⟨2834, 2953, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04aa_od7_75 :
    m7bbha_04aa_odBoxOk 7
      ⟨2953, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbha_04aa_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04aa_pPos m7bbha_04aa_pNeg m7bbha_04aa_pPosCol m7bbha_04aa_pNegCol
      4108 4114 10890 10905 8000 7
      48 1 8 1 m7bbha_04aa_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04aa_od7_75 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
