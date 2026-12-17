/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaCore

/-!
# Mixed Odd Chunk 7 for `[0.5165,0.51675]x[1.28,1.280625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m8b_16aabaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16aabaa_od7_0 :
    m8b_16aabaa_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_1 :
    m8b_16aabaa_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_2 :
    m8b_16aabaa_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_3 :
    m8b_16aabaa_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_4 :
    m8b_16aabaa_odBoxOk 7
      ⟨264, 265, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_5 :
    m8b_16aabaa_odBoxOk 7
      ⟨265, 266, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_6 :
    m8b_16aabaa_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_7 :
    m8b_16aabaa_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_8 :
    m8b_16aabaa_odBoxOk 7
      ⟨268, 269, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_9 :
    m8b_16aabaa_odBoxOk 7
      ⟨269, 270, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_10 :
    m8b_16aabaa_odBoxOk 7
      ⟨540, 541, 64, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_11 :
    m8b_16aabaa_odBoxOk 7
      ⟨541, 542, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_12 :
    m8b_16aabaa_odBoxOk 7
      ⟨542, 543, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_13 :
    m8b_16aabaa_odBoxOk 7
      ⟨543, 544, 64, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_14 :
    m8b_16aabaa_odBoxOk 7
      ⟨544, 545, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_15 :
    m8b_16aabaa_odBoxOk 7
      ⟨545, 546, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_16 :
    m8b_16aabaa_odBoxOk 7
      ⟨546, 547, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_17 :
    m8b_16aabaa_odBoxOk 7
      ⟨547, 548, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_18 :
    m8b_16aabaa_odBoxOk 7
      ⟨548, 549, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_19 :
    m8b_16aabaa_odBoxOk 7
      ⟨549, 550, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_20 :
    m8b_16aabaa_odBoxOk 7
      ⟨550, 551, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_21 :
    m8b_16aabaa_odBoxOk 7
      ⟨551, 553, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_22 :
    m8b_16aabaa_odBoxOk 7
      ⟨553, 555, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_23 :
    m8b_16aabaa_odBoxOk 7
      ⟨555, 557, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_24 :
    m8b_16aabaa_odBoxOk 7
      ⟨557, 559, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_25 :
    m8b_16aabaa_odBoxOk 7
      ⟨559, 561, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_26 :
    m8b_16aabaa_odBoxOk 7
      ⟨561, 563, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_27 :
    m8b_16aabaa_odBoxOk 7
      ⟨563, 565, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_28 :
    m8b_16aabaa_odBoxOk 7
      ⟨565, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_29 :
    m8b_16aabaa_odBoxOk 7
      ⟨569, 573, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_30 :
    m8b_16aabaa_odBoxOk 7
      ⟨573, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_31 :
    m8b_16aabaa_odBoxOk 7
      ⟨577, 581, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_32 :
    m8b_16aabaa_odBoxOk 7
      ⟨581, 585, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_33 :
    m8b_16aabaa_odBoxOk 7
      ⟨585, 589, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_34 :
    m8b_16aabaa_odBoxOk 7
      ⟨589, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_35 :
    m8b_16aabaa_odBoxOk 7
      ⟨593, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_36 :
    m8b_16aabaa_odBoxOk 7
      ⟨597, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_37 :
    m8b_16aabaa_odBoxOk 7
      ⟨601, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_38 :
    m8b_16aabaa_odBoxOk 7
      ⟨605, 613, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_39 :
    m8b_16aabaa_odBoxOk 7
      ⟨613, 621, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_40 :
    m8b_16aabaa_odBoxOk 7
      ⟨621, 629, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_41 :
    m8b_16aabaa_odBoxOk 7
      ⟨629, 637, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_42 :
    m8b_16aabaa_odBoxOk 7
      ⟨637, 645, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_43 :
    m8b_16aabaa_odBoxOk 7
      ⟨645, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_44 :
    m8b_16aabaa_odBoxOk 7
      ⟨653, 661, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_45 :
    m8b_16aabaa_odBoxOk 7
      ⟨661, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_46 :
    m8b_16aabaa_odBoxOk 7
      ⟨669, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_47 :
    m8b_16aabaa_odBoxOk 7
      ⟨677, 685, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_48 :
    m8b_16aabaa_odBoxOk 7
      ⟨685, 693, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_49 :
    m8b_16aabaa_odBoxOk 7
      ⟨693, 701, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_50 :
    m8b_16aabaa_odBoxOk 7
      ⟨701, 709, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_51 :
    m8b_16aabaa_odBoxOk 7
      ⟨709, 717, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_52 :
    m8b_16aabaa_odBoxOk 7
      ⟨717, 733, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_53 :
    m8b_16aabaa_odBoxOk 7
      ⟨733, 749, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_54 :
    m8b_16aabaa_odBoxOk 7
      ⟨749, 765, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_55 :
    m8b_16aabaa_odBoxOk 7
      ⟨765, 781, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_56 :
    m8b_16aabaa_odBoxOk 7
      ⟨781, 797, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_57 :
    m8b_16aabaa_odBoxOk 7
      ⟨797, 813, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_58 :
    m8b_16aabaa_odBoxOk 7
      ⟨813, 829, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_59 :
    m8b_16aabaa_odBoxOk 7
      ⟨829, 845, 64, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_60 :
    m8b_16aabaa_odBoxOk 7
      ⟨845, 861, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_61 :
    m8b_16aabaa_odBoxOk 7
      ⟨861, 877, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_62 :
    m8b_16aabaa_odBoxOk 7
      ⟨877, 893, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_63 :
    m8b_16aabaa_odBoxOk 7
      ⟨893, 909, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_64 :
    m8b_16aabaa_odBoxOk 7
      ⟨909, 925, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_65 :
    m8b_16aabaa_odBoxOk 7
      ⟨925, 957, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_66 :
    m8b_16aabaa_odBoxOk 7
      ⟨957, 989, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_67 :
    m8b_16aabaa_odBoxOk 7
      ⟨989, 1021, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_68 :
    m8b_16aabaa_odBoxOk 7
      ⟨1021, 1053, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_69 :
    m8b_16aabaa_odBoxOk 7
      ⟨1053, 1085, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_70 :
    m8b_16aabaa_odBoxOk 7
      ⟨1085, 1117, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_71 :
    m8b_16aabaa_odBoxOk 7
      ⟨1117, 1149, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_72 :
    m8b_16aabaa_odBoxOk 7
      ⟨1149, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_73 :
    m8b_16aabaa_odBoxOk 7
      ⟨1181, 1213, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_74 :
    m8b_16aabaa_odBoxOk 7
      ⟨1213, 1245, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_75 :
    m8b_16aabaa_odBoxOk 7
      ⟨1245, 1309, 64, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_76 :
    m8b_16aabaa_odBoxOk 7
      ⟨1309, 1373, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_77 :
    m8b_16aabaa_odBoxOk 7
      ⟨1373, 1437, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_78 :
    m8b_16aabaa_odBoxOk 7
      ⟨1437, 1501, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_79 :
    m8b_16aabaa_odBoxOk 7
      ⟨1501, 1565, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_80 :
    m8b_16aabaa_odBoxOk 7
      ⟨1565, 1629, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_81 :
    m8b_16aabaa_odBoxOk 7
      ⟨1629, 1693, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_82 :
    m8b_16aabaa_odBoxOk 7
      ⟨1693, 1757, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_83 :
    m8b_16aabaa_odBoxOk 7
      ⟨1757, 1821, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_84 :
    m8b_16aabaa_odBoxOk 7
      ⟨1821, 1885, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_85 :
    m8b_16aabaa_odBoxOk 7
      ⟨1885, 2013, 64, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_86 :
    m8b_16aabaa_odBoxOk 7
      ⟨2013, 2141, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_87 :
    m8b_16aabaa_odBoxOk 7
      ⟨2141, 2269, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_88 :
    m8b_16aabaa_odBoxOk 7
      ⟨2269, 2397, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_89 :
    m8b_16aabaa_odBoxOk 7
      ⟨2397, 2525, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_90 :
    m8b_16aabaa_odBoxOk 7
      ⟨2525, 2653, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_91 :
    m8b_16aabaa_odBoxOk 7
      ⟨2653, 2781, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_92 :
    m8b_16aabaa_odBoxOk 7
      ⟨2781, 2909, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_93 :
    m8b_16aabaa_odBoxOk 7
      ⟨2909, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 7
      48 1
      845 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 7
      48 1
      8 1 (m8b_16aabaa_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_59 <|
  hr
private theorem m8b_16aabaa_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 7
      48 1
      845 64 m8b_16aabaa_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od7_93 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_16aabaa_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 7
      48 1
      8 1 m8b_16aabaa_od7_boxes = true :=
  m8b_16aabaa_od7_ok_s0 <|
  m8b_16aabaa_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
