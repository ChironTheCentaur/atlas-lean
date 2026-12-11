/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbCore

/-!
# Mixed Odd Chunk 7 for `[0.518225,0.5184]x[1.39625,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6q1_03bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03bbb_od7_0 :
    b6q1_03bbb_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_1 :
    b6q1_03bbb_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_2 :
    b6q1_03bbb_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_3 :
    b6q1_03bbb_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_4 :
    b6q1_03bbb_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_5 :
    b6q1_03bbb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_6 :
    b6q1_03bbb_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_7 :
    b6q1_03bbb_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_8 :
    b6q1_03bbb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_9 :
    b6q1_03bbb_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_10 :
    b6q1_03bbb_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_11 :
    b6q1_03bbb_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_12 :
    b6q1_03bbb_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_13 :
    b6q1_03bbb_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_14 :
    b6q1_03bbb_odBoxOk 7
      ⟨563, 564, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_15 :
    b6q1_03bbb_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_16 :
    b6q1_03bbb_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_17 :
    b6q1_03bbb_odBoxOk 7
      ⟨566, 567, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_18 :
    b6q1_03bbb_odBoxOk 7
      ⟨1134, 1135, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_19 :
    b6q1_03bbb_odBoxOk 7
      ⟨1135, 1136, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_20 :
    b6q1_03bbb_odBoxOk 7
      ⟨1136, 1137, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_21 :
    b6q1_03bbb_odBoxOk 7
      ⟨1137, 1138, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_22 :
    b6q1_03bbb_odBoxOk 7
      ⟨1138, 1139, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_23 :
    b6q1_03bbb_odBoxOk 7
      ⟨1139, 1140, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_24 :
    b6q1_03bbb_odBoxOk 7
      ⟨570, 571, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_25 :
    b6q1_03bbb_odBoxOk 7
      ⟨571, 572, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_26 :
    b6q1_03bbb_odBoxOk 7
      ⟨572, 573, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_27 :
    b6q1_03bbb_odBoxOk 7
      ⟨573, 575, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_28 :
    b6q1_03bbb_odBoxOk 7
      ⟨575, 577, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_29 :
    b6q1_03bbb_odBoxOk 7
      ⟨577, 579, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_30 :
    b6q1_03bbb_odBoxOk 7
      ⟨579, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_31 :
    b6q1_03bbb_odBoxOk 7
      ⟨581, 585, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_32 :
    b6q1_03bbb_odBoxOk 7
      ⟨585, 589, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_33 :
    b6q1_03bbb_odBoxOk 7
      ⟨589, 593, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_34 :
    b6q1_03bbb_odBoxOk 7
      ⟨593, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_35 :
    b6q1_03bbb_odBoxOk 7
      ⟨597, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_36 :
    b6q1_03bbb_odBoxOk 7
      ⟨601, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_37 :
    b6q1_03bbb_odBoxOk 7
      ⟨605, 613, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_38 :
    b6q1_03bbb_odBoxOk 7
      ⟨613, 621, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_39 :
    b6q1_03bbb_odBoxOk 7
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_40 :
    b6q1_03bbb_odBoxOk 7
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_41 :
    b6q1_03bbb_odBoxOk 7
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_42 :
    b6q1_03bbb_odBoxOk 7
      ⟨645, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_43 :
    b6q1_03bbb_odBoxOk 7
      ⟨653, 661, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_44 :
    b6q1_03bbb_odBoxOk 7
      ⟨661, 669, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_45 :
    b6q1_03bbb_odBoxOk 7
      ⟨669, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_46 :
    b6q1_03bbb_odBoxOk 7
      ⟨685, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_47 :
    b6q1_03bbb_odBoxOk 7
      ⟨701, 717, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_48 :
    b6q1_03bbb_odBoxOk 7
      ⟨717, 733, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_49 :
    b6q1_03bbb_odBoxOk 7
      ⟨733, 749, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_50 :
    b6q1_03bbb_odBoxOk 7
      ⟨749, 765, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_51 :
    b6q1_03bbb_odBoxOk 7
      ⟨765, 781, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_52 :
    b6q1_03bbb_odBoxOk 7
      ⟨781, 797, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_53 :
    b6q1_03bbb_odBoxOk 7
      ⟨797, 813, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_54 :
    b6q1_03bbb_odBoxOk 7
      ⟨813, 829, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_55 :
    b6q1_03bbb_odBoxOk 7
      ⟨829, 845, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_56 :
    b6q1_03bbb_odBoxOk 7
      ⟨845, 861, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_57 :
    b6q1_03bbb_odBoxOk 7
      ⟨861, 893, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_58 :
    b6q1_03bbb_odBoxOk 7
      ⟨893, 925, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_59 :
    b6q1_03bbb_odBoxOk 7
      ⟨925, 957, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_60 :
    b6q1_03bbb_odBoxOk 7
      ⟨957, 989, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_61 :
    b6q1_03bbb_odBoxOk 7
      ⟨989, 1021, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_62 :
    b6q1_03bbb_odBoxOk 7
      ⟨1021, 1053, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_63 :
    b6q1_03bbb_odBoxOk 7
      ⟨1053, 1085, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_64 :
    b6q1_03bbb_odBoxOk 7
      ⟨1085, 1117, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_65 :
    b6q1_03bbb_odBoxOk 7
      ⟨1117, 1149, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_66 :
    b6q1_03bbb_odBoxOk 7
      ⟨1149, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_67 :
    b6q1_03bbb_odBoxOk 7
      ⟨1181, 1213, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_68 :
    b6q1_03bbb_odBoxOk 7
      ⟨1213, 1245, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_69 :
    b6q1_03bbb_odBoxOk 7
      ⟨1245, 1277, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_70 :
    b6q1_03bbb_odBoxOk 7
      ⟨1277, 1309, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_71 :
    b6q1_03bbb_odBoxOk 7
      ⟨1309, 1341, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_72 :
    b6q1_03bbb_odBoxOk 7
      ⟨1341, 1373, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_73 :
    b6q1_03bbb_odBoxOk 7
      ⟨1373, 1405, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_74 :
    b6q1_03bbb_odBoxOk 7
      ⟨1405, 1469, 64, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_75 :
    b6q1_03bbb_odBoxOk 7
      ⟨1469, 1533, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_76 :
    b6q1_03bbb_odBoxOk 7
      ⟨1533, 1597, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_77 :
    b6q1_03bbb_odBoxOk 7
      ⟨1597, 1661, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_78 :
    b6q1_03bbb_odBoxOk 7
      ⟨1661, 1725, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_79 :
    b6q1_03bbb_odBoxOk 7
      ⟨1725, 1789, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_80 :
    b6q1_03bbb_odBoxOk 7
      ⟨1789, 1853, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_81 :
    b6q1_03bbb_odBoxOk 7
      ⟨1853, 1917, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_82 :
    b6q1_03bbb_odBoxOk 7
      ⟨1917, 1981, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_83 :
    b6q1_03bbb_odBoxOk 7
      ⟨1981, 2045, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_84 :
    b6q1_03bbb_odBoxOk 7
      ⟨2045, 2109, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_85 :
    b6q1_03bbb_odBoxOk 7
      ⟨2109, 2173, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_86 :
    b6q1_03bbb_odBoxOk 7
      ⟨2173, 2237, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_87 :
    b6q1_03bbb_odBoxOk 7
      ⟨2237, 2301, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_88 :
    b6q1_03bbb_odBoxOk 7
      ⟨2301, 2365, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_89 :
    b6q1_03bbb_odBoxOk 7
      ⟨2365, 2429, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_90 :
    b6q1_03bbb_odBoxOk 7
      ⟨2429, 2493, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_91 :
    b6q1_03bbb_odBoxOk 7
      ⟨2493, 2621, 64, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_92 :
    b6q1_03bbb_odBoxOk 7
      ⟨2621, 2749, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_93 :
    b6q1_03bbb_odBoxOk 7
      ⟨2749, 2877, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_94 :
    b6q1_03bbb_odBoxOk 7
      ⟨5754, 5949, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_95 :
    b6q1_03bbb_odBoxOk 7
      ⟨5949, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 7
      48 1
      957 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 7
      48 1
      8 1 (b6q1_03bbb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_59 <|
  hr
private theorem b6q1_03bbb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 7
      48 1
      957 64 b6q1_03bbb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od7_95 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6q1_03bbb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 7
      48 1
      8 1 b6q1_03bbb_od7_boxes = true :=
  b6q1_03bbb_od7_ok_s0 <|
  b6q1_03bbb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
