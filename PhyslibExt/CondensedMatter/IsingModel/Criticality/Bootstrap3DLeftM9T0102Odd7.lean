/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0102Core

/-!
# Mixed Odd Chunk 7 for `[0.515,0.516]x[1.384,1.3845]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t01_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t01_02_od7_0 :
    m9t01_02_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_1 :
    m9t01_02_odBoxOk 7
      ⟨65, 66, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_2 :
    m9t01_02_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_3 :
    m9t01_02_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_4 :
    m9t01_02_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_5 :
    m9t01_02_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_6 :
    m9t01_02_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_7 :
    m9t01_02_odBoxOk 7
      ⟨137, 138, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_8 :
    m9t01_02_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_9 :
    m9t01_02_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_10 :
    m9t01_02_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_11 :
    m9t01_02_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_12 :
    m9t01_02_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_13 :
    m9t01_02_odBoxOk 7
      ⟨281, 282, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_14 :
    m9t01_02_odBoxOk 7
      ⟨564, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_15 :
    m9t01_02_odBoxOk 7
      ⟨565, 566, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_16 :
    m9t01_02_odBoxOk 7
      ⟨566, 567, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_17 :
    m9t01_02_odBoxOk 7
      ⟨567, 568, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_18 :
    m9t01_02_odBoxOk 7
      ⟨284, 285, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_19 :
    m9t01_02_odBoxOk 7
      ⟨285, 286, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_20 :
    m9t01_02_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_21 :
    m9t01_02_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_22 :
    m9t01_02_odBoxOk 7
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_23 :
    m9t01_02_odBoxOk 7
      ⟨289, 291, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_24 :
    m9t01_02_odBoxOk 7
      ⟨291, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_25 :
    m9t01_02_odBoxOk 7
      ⟨293, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_26 :
    m9t01_02_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_27 :
    m9t01_02_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_28 :
    m9t01_02_odBoxOk 7
      ⟨299, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_29 :
    m9t01_02_odBoxOk 7
      ⟨301, 305, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_30 :
    m9t01_02_odBoxOk 7
      ⟨305, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_31 :
    m9t01_02_odBoxOk 7
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_32 :
    m9t01_02_odBoxOk 7
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_33 :
    m9t01_02_odBoxOk 7
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_34 :
    m9t01_02_odBoxOk 7
      ⟨321, 325, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_35 :
    m9t01_02_odBoxOk 7
      ⟨325, 329, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_36 :
    m9t01_02_odBoxOk 7
      ⟨329, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_37 :
    m9t01_02_odBoxOk 7
      ⟨337, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_38 :
    m9t01_02_odBoxOk 7
      ⟨345, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_39 :
    m9t01_02_odBoxOk 7
      ⟨353, 361, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_40 :
    m9t01_02_odBoxOk 7
      ⟨361, 369, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_41 :
    m9t01_02_odBoxOk 7
      ⟨369, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_42 :
    m9t01_02_odBoxOk 7
      ⟨377, 385, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_43 :
    m9t01_02_odBoxOk 7
      ⟨385, 393, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_44 :
    m9t01_02_odBoxOk 7
      ⟨393, 401, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_45 :
    m9t01_02_odBoxOk 7
      ⟨401, 409, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_46 :
    m9t01_02_odBoxOk 7
      ⟨409, 417, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_47 :
    m9t01_02_odBoxOk 7
      ⟨417, 425, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_48 :
    m9t01_02_odBoxOk 7
      ⟨425, 441, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_49 :
    m9t01_02_odBoxOk 7
      ⟨441, 457, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_50 :
    m9t01_02_odBoxOk 7
      ⟨457, 473, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_51 :
    m9t01_02_odBoxOk 7
      ⟨473, 489, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_52 :
    m9t01_02_odBoxOk 7
      ⟨489, 505, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_53 :
    m9t01_02_odBoxOk 7
      ⟨505, 521, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_54 :
    m9t01_02_odBoxOk 7
      ⟨521, 537, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_55 :
    m9t01_02_odBoxOk 7
      ⟨537, 553, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_56 :
    m9t01_02_odBoxOk 7
      ⟨553, 569, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_57 :
    m9t01_02_odBoxOk 7
      ⟨569, 585, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_58 :
    m9t01_02_odBoxOk 7
      ⟨585, 601, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_59 :
    m9t01_02_odBoxOk 7
      ⟨601, 617, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_60 :
    m9t01_02_odBoxOk 7
      ⟨617, 633, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_61 :
    m9t01_02_odBoxOk 7
      ⟨633, 649, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_62 :
    m9t01_02_odBoxOk 7
      ⟨649, 665, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_63 :
    m9t01_02_odBoxOk 7
      ⟨665, 681, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_64 :
    m9t01_02_odBoxOk 7
      ⟨681, 697, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_65 :
    m9t01_02_odBoxOk 7
      ⟨697, 729, 32, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_66 :
    m9t01_02_odBoxOk 7
      ⟨729, 761, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_67 :
    m9t01_02_odBoxOk 7
      ⟨761, 793, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_68 :
    m9t01_02_odBoxOk 7
      ⟨793, 825, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_69 :
    m9t01_02_odBoxOk 7
      ⟨825, 857, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_70 :
    m9t01_02_odBoxOk 7
      ⟨857, 889, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_71 :
    m9t01_02_odBoxOk 7
      ⟨889, 921, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_72 :
    m9t01_02_odBoxOk 7
      ⟨921, 953, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_73 :
    m9t01_02_odBoxOk 7
      ⟨953, 985, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_74 :
    m9t01_02_odBoxOk 7
      ⟨985, 1017, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_75 :
    m9t01_02_odBoxOk 7
      ⟨1017, 1049, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_76 :
    m9t01_02_odBoxOk 7
      ⟨1049, 1081, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_77 :
    m9t01_02_odBoxOk 7
      ⟨1081, 1113, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_78 :
    m9t01_02_odBoxOk 7
      ⟨1113, 1177, 32, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_79 :
    m9t01_02_odBoxOk 7
      ⟨1177, 1241, 32, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_80 :
    m9t01_02_odBoxOk 7
      ⟨1241, 1305, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_81 :
    m9t01_02_odBoxOk 7
      ⟨1305, 1369, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_82 :
    m9t01_02_odBoxOk 7
      ⟨1369, 1433, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_83 :
    m9t01_02_odBoxOk 7
      ⟨2866, 2969, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_84 :
    m9t01_02_odBoxOk 7
      ⟨2969, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_02_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_02_pPos m9t01_02_pNeg m9t01_02_pPosCol m9t01_02_pNegCol
      1030 1032 2768 2769 2000 7
      48 1
      617 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_02_pPos m9t01_02_pNeg m9t01_02_pPosCol m9t01_02_pNegCol
      1030 1032 2768 2769 2000 7
      48 1
      8 1 (m9t01_02_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_59 <|
  hr
private theorem m9t01_02_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_02_pPos m9t01_02_pNeg m9t01_02_pPosCol m9t01_02_pNegCol
      1030 1032 2768 2769 2000 7
      48 1
      617 32 m9t01_02_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_02_od7_84 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t01_02_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_02_pPos m9t01_02_pNeg m9t01_02_pPosCol m9t01_02_pNegCol
      1030 1032 2768 2769 2000 7
      48 1
      8 1 m9t01_02_od7_boxes = true :=
  m9t01_02_od7_ok_s0 <|
  m9t01_02_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
