/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1007Core

/-!
# Mixed Odd Chunk 7 for `[0.516,0.517]x[1.4035,1.404]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t10_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_07_od7_0 :
    m9t10_07_odBoxOk 7
      ⟨256, 257, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_1 :
    m9t10_07_odBoxOk 7
      ⟨257, 258, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_2 :
    m9t10_07_odBoxOk 7
      ⟨258, 259, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_3 :
    m9t10_07_odBoxOk 7
      ⟨259, 260, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_4 :
    m9t10_07_odBoxOk 7
      ⟨260, 261, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_5 :
    m9t10_07_odBoxOk 7
      ⟨261, 262, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_6 :
    m9t10_07_odBoxOk 7
      ⟨262, 263, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_7 :
    m9t10_07_odBoxOk 7
      ⟨263, 264, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_8 :
    m9t10_07_odBoxOk 7
      ⟨132, 133, 16, 40, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_9 :
    m9t10_07_odBoxOk 7
      ⟨133, 134, 16, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_10 :
    m9t10_07_odBoxOk 7
      ⟨134, 135, 16, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_11 :
    m9t10_07_odBoxOk 7
      ⟨135, 136, 16, 40, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_12 :
    m9t10_07_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_13 :
    m9t10_07_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_14 :
    m9t10_07_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_15 :
    m9t10_07_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_16 :
    m9t10_07_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_17 :
    m9t10_07_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_18 :
    m9t10_07_odBoxOk 7
      ⟨278, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_19 :
    m9t10_07_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_20 :
    m9t10_07_odBoxOk 7
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_21 :
    m9t10_07_odBoxOk 7
      ⟨281, 282, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_22 :
    m9t10_07_odBoxOk 7
      ⟨282, 283, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_23 :
    m9t10_07_odBoxOk 7
      ⟨283, 284, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_24 :
    m9t10_07_odBoxOk 7
      ⟨284, 285, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_25 :
    m9t10_07_odBoxOk 7
      ⟨285, 286, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_26 :
    m9t10_07_odBoxOk 7
      ⟨286, 287, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_27 :
    m9t10_07_odBoxOk 7
      ⟨574, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_28 :
    m9t10_07_odBoxOk 7
      ⟨575, 576, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_29 :
    m9t10_07_odBoxOk 7
      ⟨576, 577, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_30 :
    m9t10_07_odBoxOk 7
      ⟨577, 578, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_31 :
    m9t10_07_odBoxOk 7
      ⟨578, 579, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_32 :
    m9t10_07_odBoxOk 7
      ⟨579, 581, 64, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_33 :
    m9t10_07_odBoxOk 7
      ⟨581, 583, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_34 :
    m9t10_07_odBoxOk 7
      ⟨583, 585, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_35 :
    m9t10_07_odBoxOk 7
      ⟨585, 587, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_36 :
    m9t10_07_odBoxOk 7
      ⟨587, 589, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_37 :
    m9t10_07_odBoxOk 7
      ⟨589, 591, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_38 :
    m9t10_07_odBoxOk 7
      ⟨591, 593, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_39 :
    m9t10_07_odBoxOk 7
      ⟨593, 595, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_40 :
    m9t10_07_odBoxOk 7
      ⟨595, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_41 :
    m9t10_07_odBoxOk 7
      ⟨597, 601, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_42 :
    m9t10_07_odBoxOk 7
      ⟨601, 605, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_43 :
    m9t10_07_odBoxOk 7
      ⟨605, 609, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_44 :
    m9t10_07_odBoxOk 7
      ⟨609, 613, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_45 :
    m9t10_07_odBoxOk 7
      ⟨613, 617, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_46 :
    m9t10_07_odBoxOk 7
      ⟨617, 621, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_47 :
    m9t10_07_odBoxOk 7
      ⟨621, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_48 :
    m9t10_07_odBoxOk 7
      ⟨625, 633, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_49 :
    m9t10_07_odBoxOk 7
      ⟨633, 641, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_50 :
    m9t10_07_odBoxOk 7
      ⟨641, 649, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_51 :
    m9t10_07_odBoxOk 7
      ⟨649, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_52 :
    m9t10_07_odBoxOk 7
      ⟨657, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_53 :
    m9t10_07_odBoxOk 7
      ⟨665, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_54 :
    m9t10_07_odBoxOk 7
      ⟨673, 681, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_55 :
    m9t10_07_odBoxOk 7
      ⟨681, 689, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_56 :
    m9t10_07_odBoxOk 7
      ⟨689, 705, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_57 :
    m9t10_07_odBoxOk 7
      ⟨705, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_58 :
    m9t10_07_odBoxOk 7
      ⟨721, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_59 :
    m9t10_07_odBoxOk 7
      ⟨737, 753, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_60 :
    m9t10_07_odBoxOk 7
      ⟨753, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_61 :
    m9t10_07_odBoxOk 7
      ⟨769, 785, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_62 :
    m9t10_07_odBoxOk 7
      ⟨785, 801, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_63 :
    m9t10_07_odBoxOk 7
      ⟨801, 817, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_64 :
    m9t10_07_odBoxOk 7
      ⟨817, 833, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_65 :
    m9t10_07_odBoxOk 7
      ⟨833, 865, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_66 :
    m9t10_07_odBoxOk 7
      ⟨865, 897, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_67 :
    m9t10_07_odBoxOk 7
      ⟨897, 929, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_68 :
    m9t10_07_odBoxOk 7
      ⟨929, 961, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_69 :
    m9t10_07_odBoxOk 7
      ⟨961, 993, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_70 :
    m9t10_07_odBoxOk 7
      ⟨993, 1025, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_71 :
    m9t10_07_odBoxOk 7
      ⟨1025, 1057, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_72 :
    m9t10_07_odBoxOk 7
      ⟨1057, 1089, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_73 :
    m9t10_07_odBoxOk 7
      ⟨1089, 1153, 64, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_74 :
    m9t10_07_odBoxOk 7
      ⟨1153, 1217, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_75 :
    m9t10_07_odBoxOk 7
      ⟨1217, 1281, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_76 :
    m9t10_07_odBoxOk 7
      ⟨1281, 1345, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_77 :
    m9t10_07_odBoxOk 7
      ⟨1345, 1409, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_78 :
    m9t10_07_odBoxOk 7
      ⟨1409, 1473, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_79 :
    m9t10_07_odBoxOk 7
      ⟨1473, 1537, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_80 :
    m9t10_07_odBoxOk 7
      ⟨1537, 1601, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_81 :
    m9t10_07_odBoxOk 7
      ⟨1601, 1729, 64, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_82 :
    m9t10_07_odBoxOk 7
      ⟨1729, 1857, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_83 :
    m9t10_07_odBoxOk 7
      ⟨1857, 1985, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_84 :
    m9t10_07_odBoxOk 7
      ⟨1985, 2113, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_85 :
    m9t10_07_odBoxOk 7
      ⟨2113, 2241, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_86 :
    m9t10_07_odBoxOk 7
      ⟨2241, 2369, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_87 :
    m9t10_07_odBoxOk 7
      ⟨2369, 2497, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_88 :
    m9t10_07_odBoxOk 7
      ⟨2497, 2625, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_89 :
    m9t10_07_odBoxOk 7
      ⟨2625, 2881, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_90 :
    m9t10_07_odBoxOk 7
      ⟨2881, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_pPos m9t10_07_pNeg m9t10_07_pPosCol m9t10_07_pNegCol
      1032 1034 2807 2808 2000 7
      48 1
      753 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_pPos m9t10_07_pNeg m9t10_07_pPosCol m9t10_07_pNegCol
      1032 1034 2807 2808 2000 7
      48 1
      8 1 (m9t10_07_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_59 <|
  hr
private theorem m9t10_07_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_pPos m9t10_07_pNeg m9t10_07_pPosCol m9t10_07_pNegCol
      1032 1034 2807 2808 2000 7
      48 1
      753 64 m9t10_07_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od7_90 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10_07_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_pPos m9t10_07_pNeg m9t10_07_pPosCol m9t10_07_pNegCol
      1032 1034 2807 2808 2000 7
      48 1
      8 1 m9t10_07_od7_boxes = true :=
  m9t10_07_od7_ok_s0 <|
  m9t10_07_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
