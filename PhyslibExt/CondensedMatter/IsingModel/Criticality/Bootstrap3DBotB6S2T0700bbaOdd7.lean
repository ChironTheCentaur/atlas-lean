/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700bbaCore

/-!
# Mixed Odd Chunk 7 for `[0.518225,0.5184]x[1.3955,1.39575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6s2t7_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2t7_00bba_od7_0 :
    b6s2t7_00bba_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_1 :
    b6s2t7_00bba_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_2 :
    b6s2t7_00bba_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_3 :
    b6s2t7_00bba_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_4 :
    b6s2t7_00bba_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_5 :
    b6s2t7_00bba_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_6 :
    b6s2t7_00bba_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_7 :
    b6s2t7_00bba_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_8 :
    b6s2t7_00bba_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_9 :
    b6s2t7_00bba_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_10 :
    b6s2t7_00bba_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_11 :
    b6s2t7_00bba_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_12 :
    b6s2t7_00bba_odBoxOk 7
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_13 :
    b6s2t7_00bba_odBoxOk 7
      ⟨281, 282, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_14 :
    b6s2t7_00bba_odBoxOk 7
      ⟨564, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_15 :
    b6s2t7_00bba_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_16 :
    b6s2t7_00bba_odBoxOk 7
      ⟨566, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_17 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1134, 1135, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_18 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1135, 1136, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_19 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1136, 1137, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_20 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1137, 1138, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_21 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1138, 1139, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_22 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1139, 1140, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_23 :
    b6s2t7_00bba_odBoxOk 7
      ⟨570, 571, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_24 :
    b6s2t7_00bba_odBoxOk 7
      ⟨571, 572, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_25 :
    b6s2t7_00bba_odBoxOk 7
      ⟨572, 573, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_26 :
    b6s2t7_00bba_odBoxOk 7
      ⟨573, 575, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_27 :
    b6s2t7_00bba_odBoxOk 7
      ⟨575, 577, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_28 :
    b6s2t7_00bba_odBoxOk 7
      ⟨577, 579, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_29 :
    b6s2t7_00bba_odBoxOk 7
      ⟨579, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_30 :
    b6s2t7_00bba_odBoxOk 7
      ⟨581, 585, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_31 :
    b6s2t7_00bba_odBoxOk 7
      ⟨585, 589, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_32 :
    b6s2t7_00bba_odBoxOk 7
      ⟨589, 593, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_33 :
    b6s2t7_00bba_odBoxOk 7
      ⟨593, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_34 :
    b6s2t7_00bba_odBoxOk 7
      ⟨597, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_35 :
    b6s2t7_00bba_odBoxOk 7
      ⟨601, 609, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_36 :
    b6s2t7_00bba_odBoxOk 7
      ⟨609, 617, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_37 :
    b6s2t7_00bba_odBoxOk 7
      ⟨617, 625, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_38 :
    b6s2t7_00bba_odBoxOk 7
      ⟨625, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_39 :
    b6s2t7_00bba_odBoxOk 7
      ⟨633, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_40 :
    b6s2t7_00bba_odBoxOk 7
      ⟨641, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_41 :
    b6s2t7_00bba_odBoxOk 7
      ⟨649, 657, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_42 :
    b6s2t7_00bba_odBoxOk 7
      ⟨657, 673, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_43 :
    b6s2t7_00bba_odBoxOk 7
      ⟨673, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_44 :
    b6s2t7_00bba_odBoxOk 7
      ⟨689, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_45 :
    b6s2t7_00bba_odBoxOk 7
      ⟨705, 721, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_46 :
    b6s2t7_00bba_odBoxOk 7
      ⟨721, 737, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_47 :
    b6s2t7_00bba_odBoxOk 7
      ⟨737, 753, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_48 :
    b6s2t7_00bba_odBoxOk 7
      ⟨753, 769, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_49 :
    b6s2t7_00bba_odBoxOk 7
      ⟨769, 785, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_50 :
    b6s2t7_00bba_odBoxOk 7
      ⟨785, 801, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_51 :
    b6s2t7_00bba_odBoxOk 7
      ⟨801, 817, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_52 :
    b6s2t7_00bba_odBoxOk 7
      ⟨817, 833, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_53 :
    b6s2t7_00bba_odBoxOk 7
      ⟨833, 865, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_54 :
    b6s2t7_00bba_odBoxOk 7
      ⟨865, 897, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_55 :
    b6s2t7_00bba_odBoxOk 7
      ⟨897, 929, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_56 :
    b6s2t7_00bba_odBoxOk 7
      ⟨929, 961, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_57 :
    b6s2t7_00bba_odBoxOk 7
      ⟨961, 993, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_58 :
    b6s2t7_00bba_odBoxOk 7
      ⟨993, 1025, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_59 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1025, 1057, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_60 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1057, 1089, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_61 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1089, 1121, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_62 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1121, 1153, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_63 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1153, 1185, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_64 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1185, 1217, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_65 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1217, 1249, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_66 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1249, 1281, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_67 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1281, 1313, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_68 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1313, 1377, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_69 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1377, 1441, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_70 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1441, 1505, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_71 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1505, 1569, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_72 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1569, 1633, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_73 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1633, 1697, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_74 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1697, 1761, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_75 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1761, 1825, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_76 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1825, 1889, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_77 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1889, 1953, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_78 :
    b6s2t7_00bba_odBoxOk 7
      ⟨1953, 2017, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_79 :
    b6s2t7_00bba_odBoxOk 7
      ⟨2017, 2081, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_80 :
    b6s2t7_00bba_odBoxOk 7
      ⟨2081, 2145, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_81 :
    b6s2t7_00bba_odBoxOk 7
      ⟨2145, 2209, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_82 :
    b6s2t7_00bba_odBoxOk 7
      ⟨2209, 2337, 64, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_83 :
    b6s2t7_00bba_odBoxOk 7
      ⟨2337, 2465, 64, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_84 :
    b6s2t7_00bba_odBoxOk 7
      ⟨2465, 2593, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_85 :
    b6s2t7_00bba_odBoxOk 7
      ⟨2593, 2721, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_86 :
    b6s2t7_00bba_odBoxOk 7
      ⟨2721, 2849, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_87 :
    b6s2t7_00bba_odBoxOk 7
      ⟨5698, 5921, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_88 :
    b6s2t7_00bba_odBoxOk 7
      ⟨5921, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00bba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 7
      48 1
      1057 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 7
      48 1
      8 1 (b6s2t7_00bba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_59 <|
  hr
private theorem b6s2t7_00bba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 7
      48 1
      1057 64 b6s2t7_00bba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00bba_od7_88 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2t7_00bba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00bba_pPos b6s2t7_00bba_pNeg b6s2t7_00bba_pPosCol b6s2t7_00bba_pNegCol
      20729 20736 55820 55830 40000 7
      48 1
      8 1 b6s2t7_00bba_od7_boxes = true :=
  b6s2t7_00bba_od7_ok_s0 <|
  b6s2t7_00bba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
