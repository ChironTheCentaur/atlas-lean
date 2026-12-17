/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL03Core

/-!
# Mixed Odd Chunk 7 for `[0.51805,0.5184]x[1.39675,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6sl_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_03_od7_0 :
    b6sl_03_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_1 :
    b6sl_03_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_2 :
    b6sl_03_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_3 :
    b6sl_03_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_4 :
    b6sl_03_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_5 :
    b6sl_03_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_6 :
    b6sl_03_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_7 :
    b6sl_03_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_8 :
    b6sl_03_odBoxOk 7
      ⟨136, 137, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_9 :
    b6sl_03_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_10 :
    b6sl_03_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_11 :
    b6sl_03_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_12 :
    b6sl_03_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_13 :
    b6sl_03_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_14 :
    b6sl_03_odBoxOk 7
      ⟨279, 280, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_15 :
    b6sl_03_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_16 :
    b6sl_03_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_17 :
    b6sl_03_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_18 :
    b6sl_03_odBoxOk 7
      ⟨1126, 1127, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_19 :
    b6sl_03_odBoxOk 7
      ⟨1127, 1128, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_20 :
    b6sl_03_odBoxOk 7
      ⟨1128, 1129, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_21 :
    b6sl_03_odBoxOk 7
      ⟨1129, 1130, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_22 :
    b6sl_03_odBoxOk 7
      ⟨1130, 1131, 128, 40, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_23 :
    b6sl_03_odBoxOk 7
      ⟨1131, 1132, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_24 :
    b6sl_03_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_25 :
    b6sl_03_odBoxOk 7
      ⟨1133, 1134, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_26 :
    b6sl_03_odBoxOk 7
      ⟨567, 568, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_27 :
    b6sl_03_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_28 :
    b6sl_03_odBoxOk 7
      ⟨569, 570, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_29 :
    b6sl_03_odBoxOk 7
      ⟨285, 286, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_30 :
    b6sl_03_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_31 :
    b6sl_03_odBoxOk 7
      ⟨287, 288, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_32 :
    b6sl_03_odBoxOk 7
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_33 :
    b6sl_03_odBoxOk 7
      ⟨289, 291, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_34 :
    b6sl_03_odBoxOk 7
      ⟨291, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_35 :
    b6sl_03_odBoxOk 7
      ⟨293, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_36 :
    b6sl_03_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_37 :
    b6sl_03_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_38 :
    b6sl_03_odBoxOk 7
      ⟨299, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_39 :
    b6sl_03_odBoxOk 7
      ⟨301, 305, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_40 :
    b6sl_03_odBoxOk 7
      ⟨305, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_41 :
    b6sl_03_odBoxOk 7
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_42 :
    b6sl_03_odBoxOk 7
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_43 :
    b6sl_03_odBoxOk 7
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_44 :
    b6sl_03_odBoxOk 7
      ⟨321, 325, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_45 :
    b6sl_03_odBoxOk 7
      ⟨325, 329, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_46 :
    b6sl_03_odBoxOk 7
      ⟨329, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_47 :
    b6sl_03_odBoxOk 7
      ⟨337, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_48 :
    b6sl_03_odBoxOk 7
      ⟨345, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_49 :
    b6sl_03_odBoxOk 7
      ⟨353, 361, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_50 :
    b6sl_03_odBoxOk 7
      ⟨361, 369, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_51 :
    b6sl_03_odBoxOk 7
      ⟨369, 377, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_52 :
    b6sl_03_odBoxOk 7
      ⟨377, 385, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_53 :
    b6sl_03_odBoxOk 7
      ⟨385, 393, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_54 :
    b6sl_03_odBoxOk 7
      ⟨393, 401, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_55 :
    b6sl_03_odBoxOk 7
      ⟨401, 409, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_56 :
    b6sl_03_odBoxOk 7
      ⟨409, 417, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_57 :
    b6sl_03_odBoxOk 7
      ⟨417, 425, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_58 :
    b6sl_03_odBoxOk 7
      ⟨425, 441, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_59 :
    b6sl_03_odBoxOk 7
      ⟨441, 457, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_60 :
    b6sl_03_odBoxOk 7
      ⟨457, 473, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_61 :
    b6sl_03_odBoxOk 7
      ⟨473, 489, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_62 :
    b6sl_03_odBoxOk 7
      ⟨489, 505, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_63 :
    b6sl_03_odBoxOk 7
      ⟨505, 521, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_64 :
    b6sl_03_odBoxOk 7
      ⟨521, 537, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_65 :
    b6sl_03_odBoxOk 7
      ⟨537, 553, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_66 :
    b6sl_03_odBoxOk 7
      ⟨553, 569, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_67 :
    b6sl_03_odBoxOk 7
      ⟨569, 585, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_68 :
    b6sl_03_odBoxOk 7
      ⟨585, 601, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_69 :
    b6sl_03_odBoxOk 7
      ⟨601, 617, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_70 :
    b6sl_03_odBoxOk 7
      ⟨617, 633, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_71 :
    b6sl_03_odBoxOk 7
      ⟨633, 649, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_72 :
    b6sl_03_odBoxOk 7
      ⟨649, 665, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_73 :
    b6sl_03_odBoxOk 7
      ⟨665, 697, 32, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_74 :
    b6sl_03_odBoxOk 7
      ⟨697, 729, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_75 :
    b6sl_03_odBoxOk 7
      ⟨729, 761, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_76 :
    b6sl_03_odBoxOk 7
      ⟨761, 793, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_77 :
    b6sl_03_odBoxOk 7
      ⟨793, 825, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_78 :
    b6sl_03_odBoxOk 7
      ⟨825, 857, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_79 :
    b6sl_03_odBoxOk 7
      ⟨857, 889, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_80 :
    b6sl_03_odBoxOk 7
      ⟨889, 921, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_81 :
    b6sl_03_odBoxOk 7
      ⟨921, 953, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_82 :
    b6sl_03_odBoxOk 7
      ⟨953, 985, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_83 :
    b6sl_03_odBoxOk 7
      ⟨985, 1017, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_84 :
    b6sl_03_odBoxOk 7
      ⟨1017, 1049, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_85 :
    b6sl_03_odBoxOk 7
      ⟨1049, 1113, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_86 :
    b6sl_03_odBoxOk 7
      ⟨1113, 1177, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_87 :
    b6sl_03_odBoxOk 7
      ⟨1177, 1241, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_88 :
    b6sl_03_odBoxOk 7
      ⟨1241, 1305, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_89 :
    b6sl_03_odBoxOk 7
      ⟨1305, 1369, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_90 :
    b6sl_03_odBoxOk 7
      ⟨1369, 1433, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_91 :
    b6sl_03_odBoxOk 7
      ⟨2866, 2969, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_92 :
    b6sl_03_odBoxOk 7
      ⟨2969, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_03_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 7
      48 1
      457 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 7
      48 1
      8 1 (b6sl_03_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_59 <|
  hr
private theorem b6sl_03_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 7
      48 1
      457 32 b6sl_03_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_03_od7_92 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sl_03_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_03_pPos b6sl_03_pNeg b6sl_03_pPosCol b6sl_03_pNegCol
      10361 10368 27935 27940 20000 7
      48 1
      8 1 b6sl_03_od7_boxes = true :=
  b6sl_03_od7_ok_s0 <|
  b6sl_03_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
