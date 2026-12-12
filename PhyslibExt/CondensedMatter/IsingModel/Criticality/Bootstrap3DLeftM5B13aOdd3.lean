/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B13aCore

/-!
# Mixed Odd Chunk 3 for `[0.509,0.5105]x[1.305,1.3075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m5b_13a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_13a_od3_0 :
    m5b_13a_odBoxOk 3
      ⟨64, 65, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_1 :
    m5b_13a_odBoxOk 3
      ⟨65, 66, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_2 :
    m5b_13a_odBoxOk 3
      ⟨66, 67, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_3 :
    m5b_13a_odBoxOk 3
      ⟨67, 68, 16, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_4 :
    m5b_13a_odBoxOk 3
      ⟨136, 137, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_5 :
    m5b_13a_odBoxOk 3
      ⟨137, 138, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_6 :
    m5b_13a_odBoxOk 3
      ⟨138, 139, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_7 :
    m5b_13a_odBoxOk 3
      ⟨139, 140, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_8 :
    m5b_13a_odBoxOk 3
      ⟨140, 141, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_9 :
    m5b_13a_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_10 :
    m5b_13a_odBoxOk 3
      ⟨142, 143, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_11 :
    m5b_13a_odBoxOk 3
      ⟨143, 144, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_12 :
    m5b_13a_odBoxOk 3
      ⟨288, 289, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_13 :
    m5b_13a_odBoxOk 3
      ⟨289, 290, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_14 :
    m5b_13a_odBoxOk 3
      ⟨290, 291, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_15 :
    m5b_13a_odBoxOk 3
      ⟨291, 293, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_16 :
    m5b_13a_odBoxOk 3
      ⟨293, 295, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_17 :
    m5b_13a_odBoxOk 3
      ⟨295, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_18 :
    m5b_13a_odBoxOk 3
      ⟨297, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_19 :
    m5b_13a_odBoxOk 3
      ⟨299, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_20 :
    m5b_13a_odBoxOk 3
      ⟨301, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_21 :
    m5b_13a_odBoxOk 3
      ⟨303, 305, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_22 :
    m5b_13a_odBoxOk 3
      ⟨305, 307, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_23 :
    m5b_13a_odBoxOk 3
      ⟨307, 309, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_24 :
    m5b_13a_odBoxOk 3
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_25 :
    m5b_13a_odBoxOk 3
      ⟨311, 313, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_26 :
    m5b_13a_odBoxOk 3
      ⟨313, 315, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_27 :
    m5b_13a_odBoxOk 3
      ⟨315, 317, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_28 :
    m5b_13a_odBoxOk 3
      ⟨317, 321, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_29 :
    m5b_13a_odBoxOk 3
      ⟨321, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_30 :
    m5b_13a_odBoxOk 3
      ⟨325, 329, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_31 :
    m5b_13a_odBoxOk 3
      ⟨329, 333, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_32 :
    m5b_13a_odBoxOk 3
      ⟨333, 337, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_33 :
    m5b_13a_odBoxOk 3
      ⟨337, 341, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_34 :
    m5b_13a_odBoxOk 3
      ⟨341, 345, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_35 :
    m5b_13a_odBoxOk 3
      ⟨345, 349, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_36 :
    m5b_13a_odBoxOk 3
      ⟨349, 353, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_37 :
    m5b_13a_odBoxOk 3
      ⟨353, 357, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_38 :
    m5b_13a_odBoxOk 3
      ⟨357, 361, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_39 :
    m5b_13a_odBoxOk 3
      ⟨361, 369, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_40 :
    m5b_13a_odBoxOk 3
      ⟨369, 377, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_41 :
    m5b_13a_odBoxOk 3
      ⟨377, 385, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_42 :
    m5b_13a_odBoxOk 3
      ⟨385, 393, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_43 :
    m5b_13a_odBoxOk 3
      ⟨393, 401, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_44 :
    m5b_13a_odBoxOk 3
      ⟨401, 409, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_45 :
    m5b_13a_odBoxOk 3
      ⟨409, 417, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_46 :
    m5b_13a_odBoxOk 3
      ⟨417, 425, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_47 :
    m5b_13a_odBoxOk 3
      ⟨425, 433, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_48 :
    m5b_13a_odBoxOk 3
      ⟨433, 441, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_49 :
    m5b_13a_odBoxOk 3
      ⟨441, 449, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_50 :
    m5b_13a_odBoxOk 3
      ⟨449, 457, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_51 :
    m5b_13a_odBoxOk 3
      ⟨457, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_52 :
    m5b_13a_odBoxOk 3
      ⟨473, 489, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_53 :
    m5b_13a_odBoxOk 3
      ⟨489, 505, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_54 :
    m5b_13a_odBoxOk 3
      ⟨505, 521, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_55 :
    m5b_13a_odBoxOk 3
      ⟨521, 537, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_56 :
    m5b_13a_odBoxOk 3
      ⟨537, 553, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_57 :
    m5b_13a_odBoxOk 3
      ⟨553, 569, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_58 :
    m5b_13a_odBoxOk 3
      ⟨569, 585, 64, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_59 :
    m5b_13a_odBoxOk 3
      ⟨585, 601, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_60 :
    m5b_13a_odBoxOk 3
      ⟨601, 617, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_61 :
    m5b_13a_odBoxOk 3
      ⟨617, 633, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_62 :
    m5b_13a_odBoxOk 3
      ⟨633, 649, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_63 :
    m5b_13a_odBoxOk 3
      ⟨649, 681, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_64 :
    m5b_13a_odBoxOk 3
      ⟨681, 713, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_65 :
    m5b_13a_odBoxOk 3
      ⟨713, 745, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_66 :
    m5b_13a_odBoxOk 3
      ⟨745, 777, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_67 :
    m5b_13a_odBoxOk 3
      ⟨777, 809, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_68 :
    m5b_13a_odBoxOk 3
      ⟨809, 841, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_69 :
    m5b_13a_odBoxOk 3
      ⟨841, 873, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_70 :
    m5b_13a_odBoxOk 3
      ⟨873, 905, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_71 :
    m5b_13a_odBoxOk 3
      ⟨905, 937, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_72 :
    m5b_13a_odBoxOk 3
      ⟨937, 969, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_73 :
    m5b_13a_odBoxOk 3
      ⟨969, 1001, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_74 :
    m5b_13a_odBoxOk 3
      ⟨1001, 1033, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_75 :
    m5b_13a_odBoxOk 3
      ⟨1033, 1097, 64, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_76 :
    m5b_13a_odBoxOk 3
      ⟨1097, 1161, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_77 :
    m5b_13a_odBoxOk 3
      ⟨1161, 1225, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_78 :
    m5b_13a_odBoxOk 3
      ⟨1225, 1289, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_79 :
    m5b_13a_odBoxOk 3
      ⟨1289, 1353, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_80 :
    m5b_13a_odBoxOk 3
      ⟨1353, 1417, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_81 :
    m5b_13a_odBoxOk 3
      ⟨1417, 1481, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_82 :
    m5b_13a_odBoxOk 3
      ⟨1481, 1545, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_83 :
    m5b_13a_odBoxOk 3
      ⟨1545, 1609, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_84 :
    m5b_13a_odBoxOk 3
      ⟨1609, 1673, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_85 :
    m5b_13a_odBoxOk 3
      ⟨1673, 1737, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_86 :
    m5b_13a_odBoxOk 3
      ⟨1737, 1801, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_87 :
    m5b_13a_odBoxOk 3
      ⟨1801, 1929, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_88 :
    m5b_13a_odBoxOk 3
      ⟨1929, 2057, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_89 :
    m5b_13a_odBoxOk 3
      ⟨2057, 2185, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_90 :
    m5b_13a_odBoxOk 3
      ⟨2185, 2313, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_91 :
    m5b_13a_odBoxOk 3
      ⟨2313, 2441, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_92 :
    m5b_13a_odBoxOk 3
      ⟨2441, 2569, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_93 :
    m5b_13a_odBoxOk 3
      ⟨2569, 2697, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_94 :
    m5b_13a_odBoxOk 3
      ⟨2697, 2825, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_95 :
    m5b_13a_odBoxOk 3
      ⟨5650, 5897, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_96 :
    m5b_13a_odBoxOk 3
      ⟨5897, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_13a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_13a_pPos m5b_13a_pNeg m5b_13a_pPosCol m5b_13a_pNegCol
      1018 1021 2610 2615 2000 3
      48 1
      601 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_13a_pPos m5b_13a_pNeg m5b_13a_pPosCol m5b_13a_pNegCol
      1018 1021 2610 2615 2000 3
      48 1
      4 1 (m5b_13a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_59 <|
  hr
private theorem m5b_13a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_13a_pPos m5b_13a_pNeg m5b_13a_pPosCol m5b_13a_pNegCol
      1018 1021 2610 2615 2000 3
      48 1
      601 64 m5b_13a_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_13a_od3_96 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_13a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_13a_pPos m5b_13a_pNeg m5b_13a_pPosCol m5b_13a_pNegCol
      1018 1021 2610 2615 2000 3
      48 1
      4 1 m5b_13a_od3_boxes = true :=
  m5b_13a_od3_ok_s0 <|
  m5b_13a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
