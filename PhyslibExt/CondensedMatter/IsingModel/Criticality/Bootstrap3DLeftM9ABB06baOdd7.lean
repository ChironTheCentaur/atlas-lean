/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB06baCore

/-!
# Mixed Odd Chunk 7 for `[0.5165,0.517]x[1.381875,1.382656]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9abb_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_06ba_od7_0 :
    m9abb_06ba_odBoxOk 7
      ⟨64, 65, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_1 :
    m9abb_06ba_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_2 :
    m9abb_06ba_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_3 :
    m9abb_06ba_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_4 :
    m9abb_06ba_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_5 :
    m9abb_06ba_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_6 :
    m9abb_06ba_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_7 :
    m9abb_06ba_odBoxOk 7
      ⟨136, 137, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_8 :
    m9abb_06ba_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_9 :
    m9abb_06ba_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_10 :
    m9abb_06ba_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_11 :
    m9abb_06ba_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_12 :
    m9abb_06ba_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_13 :
    m9abb_06ba_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_14 :
    m9abb_06ba_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_15 :
    m9abb_06ba_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_16 :
    m9abb_06ba_odBoxOk 7
      ⟨563, 564, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_17 :
    m9abb_06ba_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_18 :
    m9abb_06ba_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_19 :
    m9abb_06ba_odBoxOk 7
      ⟨566, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_20 :
    m9abb_06ba_odBoxOk 7
      ⟨567, 568, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_21 :
    m9abb_06ba_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_22 :
    m9abb_06ba_odBoxOk 7
      ⟨569, 570, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_23 :
    m9abb_06ba_odBoxOk 7
      ⟨570, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_24 :
    m9abb_06ba_odBoxOk 7
      ⟨571, 573, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_25 :
    m9abb_06ba_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_26 :
    m9abb_06ba_odBoxOk 7
      ⟨575, 577, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_27 :
    m9abb_06ba_odBoxOk 7
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_28 :
    m9abb_06ba_odBoxOk 7
      ⟨579, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_29 :
    m9abb_06ba_odBoxOk 7
      ⟨581, 585, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_30 :
    m9abb_06ba_odBoxOk 7
      ⟨585, 589, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_31 :
    m9abb_06ba_odBoxOk 7
      ⟨589, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_32 :
    m9abb_06ba_odBoxOk 7
      ⟨593, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_33 :
    m9abb_06ba_odBoxOk 7
      ⟨597, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_34 :
    m9abb_06ba_odBoxOk 7
      ⟨601, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_35 :
    m9abb_06ba_odBoxOk 7
      ⟨605, 613, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_36 :
    m9abb_06ba_odBoxOk 7
      ⟨613, 621, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_37 :
    m9abb_06ba_odBoxOk 7
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_38 :
    m9abb_06ba_odBoxOk 7
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_39 :
    m9abb_06ba_odBoxOk 7
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_40 :
    m9abb_06ba_odBoxOk 7
      ⟨645, 653, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_41 :
    m9abb_06ba_odBoxOk 7
      ⟨653, 661, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_42 :
    m9abb_06ba_odBoxOk 7
      ⟨661, 669, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_43 :
    m9abb_06ba_odBoxOk 7
      ⟨669, 685, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_44 :
    m9abb_06ba_odBoxOk 7
      ⟨685, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_45 :
    m9abb_06ba_odBoxOk 7
      ⟨701, 717, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_46 :
    m9abb_06ba_odBoxOk 7
      ⟨717, 733, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_47 :
    m9abb_06ba_odBoxOk 7
      ⟨733, 749, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_48 :
    m9abb_06ba_odBoxOk 7
      ⟨749, 765, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_49 :
    m9abb_06ba_odBoxOk 7
      ⟨765, 781, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_50 :
    m9abb_06ba_odBoxOk 7
      ⟨781, 797, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_51 :
    m9abb_06ba_odBoxOk 7
      ⟨797, 813, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_52 :
    m9abb_06ba_odBoxOk 7
      ⟨813, 829, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_53 :
    m9abb_06ba_odBoxOk 7
      ⟨829, 845, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_54 :
    m9abb_06ba_odBoxOk 7
      ⟨845, 861, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_55 :
    m9abb_06ba_odBoxOk 7
      ⟨861, 877, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_56 :
    m9abb_06ba_odBoxOk 7
      ⟨877, 893, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_57 :
    m9abb_06ba_odBoxOk 7
      ⟨893, 925, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_58 :
    m9abb_06ba_odBoxOk 7
      ⟨925, 957, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_59 :
    m9abb_06ba_odBoxOk 7
      ⟨957, 989, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_60 :
    m9abb_06ba_odBoxOk 7
      ⟨989, 1021, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_61 :
    m9abb_06ba_odBoxOk 7
      ⟨1021, 1053, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_62 :
    m9abb_06ba_odBoxOk 7
      ⟨1053, 1085, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_63 :
    m9abb_06ba_odBoxOk 7
      ⟨1085, 1117, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_64 :
    m9abb_06ba_odBoxOk 7
      ⟨1117, 1149, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_65 :
    m9abb_06ba_odBoxOk 7
      ⟨1149, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_66 :
    m9abb_06ba_odBoxOk 7
      ⟨1181, 1213, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_67 :
    m9abb_06ba_odBoxOk 7
      ⟨1213, 1245, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_68 :
    m9abb_06ba_odBoxOk 7
      ⟨1245, 1277, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_69 :
    m9abb_06ba_odBoxOk 7
      ⟨1277, 1309, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_70 :
    m9abb_06ba_odBoxOk 7
      ⟨1309, 1341, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_71 :
    m9abb_06ba_odBoxOk 7
      ⟨1341, 1373, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_72 :
    m9abb_06ba_odBoxOk 7
      ⟨1373, 1405, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_73 :
    m9abb_06ba_odBoxOk 7
      ⟨1405, 1437, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_74 :
    m9abb_06ba_odBoxOk 7
      ⟨1437, 1469, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_75 :
    m9abb_06ba_odBoxOk 7
      ⟨1469, 1533, 64, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_76 :
    m9abb_06ba_odBoxOk 7
      ⟨1533, 1597, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_77 :
    m9abb_06ba_odBoxOk 7
      ⟨1597, 1661, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_78 :
    m9abb_06ba_odBoxOk 7
      ⟨1661, 1725, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_79 :
    m9abb_06ba_odBoxOk 7
      ⟨1725, 1789, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_80 :
    m9abb_06ba_odBoxOk 7
      ⟨1789, 1853, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_81 :
    m9abb_06ba_odBoxOk 7
      ⟨1853, 1917, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_82 :
    m9abb_06ba_odBoxOk 7
      ⟨1917, 1981, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_83 :
    m9abb_06ba_odBoxOk 7
      ⟨1981, 2045, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_84 :
    m9abb_06ba_odBoxOk 7
      ⟨2045, 2109, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_85 :
    m9abb_06ba_odBoxOk 7
      ⟨2109, 2173, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_86 :
    m9abb_06ba_odBoxOk 7
      ⟨2173, 2237, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_87 :
    m9abb_06ba_odBoxOk 7
      ⟨2237, 2301, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_88 :
    m9abb_06ba_odBoxOk 7
      ⟨2301, 2365, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_89 :
    m9abb_06ba_odBoxOk 7
      ⟨2365, 2493, 64, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_90 :
    m9abb_06ba_odBoxOk 7
      ⟨2493, 2621, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_91 :
    m9abb_06ba_odBoxOk 7
      ⟨2621, 2749, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_92 :
    m9abb_06ba_odBoxOk 7
      ⟨2749, 2877, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_93 :
    m9abb_06ba_odBoxOk 7
      ⟨5754, 5949, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_94 :
    m9abb_06ba_odBoxOk 7
      ⟨5949, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06ba_pPos m9abb_06ba_pNeg m9abb_06ba_pPosCol m9abb_06ba_pNegCol
      16528 16544 44220 44245 32000 7
      48 1
      989 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06ba_pPos m9abb_06ba_pNeg m9abb_06ba_pPosCol m9abb_06ba_pNegCol
      16528 16544 44220 44245 32000 7
      48 1
      8 1 (m9abb_06ba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_59 <|
  hr
private theorem m9abb_06ba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06ba_pPos m9abb_06ba_pNeg m9abb_06ba_pPosCol m9abb_06ba_pNegCol
      16528 16544 44220 44245 32000 7
      48 1
      989 64 m9abb_06ba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od7_94 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_06ba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06ba_pPos m9abb_06ba_pNeg m9abb_06ba_pPosCol m9abb_06ba_pNegCol
      16528 16544 44220 44245 32000 7
      48 1
      8 1 m9abb_06ba_od7_boxes = true :=
  m9abb_06ba_od7_ok_s0 <|
  m9abb_06ba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
