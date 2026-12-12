/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1007Core

/-!
# Mixed Odd Chunk 3 for `[0.516,0.517]x[1.4035,1.404]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t10_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_07_od3_0 :
    m9t10_07_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_1 :
    m9t10_07_odBoxOk 3
      ⟨257, 259, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_2 :
    m9t10_07_odBoxOk 3
      ⟨259, 263, 64, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_3 :
    m9t10_07_odBoxOk 3
      ⟨263, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_4 :
    m9t10_07_odBoxOk 3
      ⟨267, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_5 :
    m9t10_07_odBoxOk 3
      ⟨271, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_6 :
    m9t10_07_odBoxOk 3
      ⟨275, 279, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_7 :
    m9t10_07_odBoxOk 3
      ⟨279, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_8 :
    m9t10_07_odBoxOk 3
      ⟨283, 285, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_9 :
    m9t10_07_odBoxOk 3
      ⟨285, 287, 64, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_10 :
    m9t10_07_odBoxOk 3
      ⟨287, 289, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_11 :
    m9t10_07_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_12 :
    m9t10_07_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_13 :
    m9t10_07_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_14 :
    m9t10_07_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_15 :
    m9t10_07_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_16 :
    m9t10_07_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_17 :
    m9t10_07_odBoxOk 3
      ⟨295, 296, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_18 :
    m9t10_07_odBoxOk 3
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_19 :
    m9t10_07_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_20 :
    m9t10_07_odBoxOk 3
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_21 :
    m9t10_07_odBoxOk 3
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_22 :
    m9t10_07_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_23 :
    m9t10_07_odBoxOk 3
      ⟨597, 598, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_24 :
    m9t10_07_odBoxOk 3
      ⟨598, 599, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_25 :
    m9t10_07_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_26 :
    m9t10_07_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_27 :
    m9t10_07_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_28 :
    m9t10_07_odBoxOk 3
      ⟨602, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_29 :
    m9t10_07_odBoxOk 3
      ⟨603, 605, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_30 :
    m9t10_07_odBoxOk 3
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_31 :
    m9t10_07_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_32 :
    m9t10_07_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_33 :
    m9t10_07_odBoxOk 3
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_34 :
    m9t10_07_odBoxOk 3
      ⟨613, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_35 :
    m9t10_07_odBoxOk 3
      ⟨617, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_36 :
    m9t10_07_odBoxOk 3
      ⟨621, 625, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_37 :
    m9t10_07_odBoxOk 3
      ⟨625, 629, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_38 :
    m9t10_07_odBoxOk 3
      ⟨629, 633, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_39 :
    m9t10_07_odBoxOk 3
      ⟨633, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_40 :
    m9t10_07_odBoxOk 3
      ⟨641, 649, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_41 :
    m9t10_07_odBoxOk 3
      ⟨649, 657, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_42 :
    m9t10_07_odBoxOk 3
      ⟨657, 665, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_43 :
    m9t10_07_odBoxOk 3
      ⟨665, 673, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_44 :
    m9t10_07_odBoxOk 3
      ⟨673, 681, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_45 :
    m9t10_07_odBoxOk 3
      ⟨681, 689, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_46 :
    m9t10_07_odBoxOk 3
      ⟨689, 705, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_47 :
    m9t10_07_odBoxOk 3
      ⟨705, 721, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_48 :
    m9t10_07_odBoxOk 3
      ⟨721, 737, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_49 :
    m9t10_07_odBoxOk 3
      ⟨737, 753, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_50 :
    m9t10_07_odBoxOk 3
      ⟨753, 769, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_51 :
    m9t10_07_odBoxOk 3
      ⟨769, 785, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_52 :
    m9t10_07_odBoxOk 3
      ⟨785, 801, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_53 :
    m9t10_07_odBoxOk 3
      ⟨801, 817, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_54 :
    m9t10_07_odBoxOk 3
      ⟨817, 833, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_55 :
    m9t10_07_odBoxOk 3
      ⟨833, 849, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_56 :
    m9t10_07_odBoxOk 3
      ⟨849, 865, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_57 :
    m9t10_07_odBoxOk 3
      ⟨865, 897, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_58 :
    m9t10_07_odBoxOk 3
      ⟨897, 929, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_59 :
    m9t10_07_odBoxOk 3
      ⟨929, 961, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_60 :
    m9t10_07_odBoxOk 3
      ⟨961, 993, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_61 :
    m9t10_07_odBoxOk 3
      ⟨993, 1025, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_62 :
    m9t10_07_odBoxOk 3
      ⟨1025, 1057, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_63 :
    m9t10_07_odBoxOk 3
      ⟨1057, 1089, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_64 :
    m9t10_07_odBoxOk 3
      ⟨1089, 1121, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_65 :
    m9t10_07_odBoxOk 3
      ⟨1121, 1153, 128, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_66 :
    m9t10_07_odBoxOk 3
      ⟨1153, 1185, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_67 :
    m9t10_07_odBoxOk 3
      ⟨1185, 1217, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_68 :
    m9t10_07_odBoxOk 3
      ⟨1217, 1249, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_69 :
    m9t10_07_odBoxOk 3
      ⟨1249, 1281, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_70 :
    m9t10_07_odBoxOk 3
      ⟨1281, 1313, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_71 :
    m9t10_07_odBoxOk 3
      ⟨1313, 1345, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_72 :
    m9t10_07_odBoxOk 3
      ⟨1345, 1377, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_73 :
    m9t10_07_odBoxOk 3
      ⟨1377, 1441, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_74 :
    m9t10_07_odBoxOk 3
      ⟨1441, 1505, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_75 :
    m9t10_07_odBoxOk 3
      ⟨1505, 1569, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_76 :
    m9t10_07_odBoxOk 3
      ⟨1569, 1633, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_77 :
    m9t10_07_odBoxOk 3
      ⟨1633, 1697, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_78 :
    m9t10_07_odBoxOk 3
      ⟨1697, 1761, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_79 :
    m9t10_07_odBoxOk 3
      ⟨1761, 1825, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_80 :
    m9t10_07_odBoxOk 3
      ⟨1825, 1889, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_81 :
    m9t10_07_odBoxOk 3
      ⟨1889, 1953, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_82 :
    m9t10_07_odBoxOk 3
      ⟨1953, 2017, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_83 :
    m9t10_07_odBoxOk 3
      ⟨2017, 2081, 128, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_84 :
    m9t10_07_odBoxOk 3
      ⟨2081, 2209, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_85 :
    m9t10_07_odBoxOk 3
      ⟨2209, 2337, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_86 :
    m9t10_07_odBoxOk 3
      ⟨2337, 2465, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_87 :
    m9t10_07_odBoxOk 3
      ⟨2465, 2593, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_88 :
    m9t10_07_odBoxOk 3
      ⟨2593, 2721, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_89 :
    m9t10_07_odBoxOk 3
      ⟨2721, 2849, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_90 :
    m9t10_07_odBoxOk 3
      ⟨2849, 2977, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_91 :
    m9t10_07_odBoxOk 3
      ⟨2977, 3105, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_92 :
    m9t10_07_odBoxOk 3
      ⟨3105, 3361, 128, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_93 :
    m9t10_07_odBoxOk 3
      ⟨3361, 3617, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_94 :
    m9t10_07_odBoxOk 3
      ⟨3617, 3873, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_95 :
    m9t10_07_odBoxOk 3
      ⟨3873, 4129, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_96 :
    m9t10_07_odBoxOk 3
      ⟨4129, 4385, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_97 :
    m9t10_07_odBoxOk 3
      ⟨4385, 4641, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_98 :
    m9t10_07_odBoxOk 3
      ⟨4641, 4897, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_99 :
    m9t10_07_odBoxOk 3
      ⟨4897, 5153, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_100 :
    m9t10_07_odBoxOk 3
      ⟨5153, 5665, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_101 :
    m9t10_07_odBoxOk 3
      ⟨5665, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_07_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_pPos m9t10_07_pNeg m9t10_07_pPosCol m9t10_07_pNegCol
      1032 1034 2807 2808 2000 3
      48 1
      961 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_pPos m9t10_07_pNeg m9t10_07_pPosCol m9t10_07_pNegCol
      1032 1034 2807 2808 2000 3
      48 1
      4 1 (m9t10_07_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_59 <|
  hr
private theorem m9t10_07_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_pPos m9t10_07_pNeg m9t10_07_pPosCol m9t10_07_pNegCol
      1032 1034 2807 2808 2000 3
      48 1
      961 128 m9t10_07_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_07_od3_101 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10_07_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_07_pPos m9t10_07_pNeg m9t10_07_pPosCol m9t10_07_pNegCol
      1032 1034 2807 2808 2000 3
      48 1
      4 1 m9t10_07_od3_boxes = true :=
  m9t10_07_od3_ok_s0 <|
  m9t10_07_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
