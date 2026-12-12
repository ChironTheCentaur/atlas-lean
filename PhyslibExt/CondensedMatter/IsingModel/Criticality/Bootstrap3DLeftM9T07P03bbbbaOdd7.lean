/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaCore

/-!
# Mixed Odd Chunk 7 for `[0.516875,0.517]x[1.39725,1.397375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t07p_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_03bbbba_od7_0 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨64, 65, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_1 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_2 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨66, 67, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_3 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_4 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_5 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_6 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_7 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_8 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_9 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_10 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_11 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨558, 559, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_12 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨559, 560, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_13 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨560, 561, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_14 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1122, 1123, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_15 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1123, 1124, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_16 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1124, 1125, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_17 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1125, 1126, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_18 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1126, 1127, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_19 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1127, 1128, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_20 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨564, 565, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_21 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_22 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨566, 567, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_23 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨567, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_24 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨569, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_25 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨571, 573, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_26 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨573, 577, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_27 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨577, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_28 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨581, 585, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_29 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨585, 589, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_30 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨589, 597, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_31 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨597, 605, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_32 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_33 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_34 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_35 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨629, 637, 64, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_36 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨637, 653, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_37 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨653, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_38 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨669, 685, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_39 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨685, 701, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_40 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨701, 717, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_41 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨717, 733, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_42 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨733, 749, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_43 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨749, 765, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_44 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨765, 781, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_45 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨781, 797, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_46 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨797, 829, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_47 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨829, 861, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_48 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨861, 893, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_49 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨893, 925, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_50 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨925, 957, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_51 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨957, 989, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_52 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨989, 1021, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_53 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1021, 1053, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_54 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1053, 1085, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_55 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1085, 1117, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_56 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1117, 1149, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_57 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1149, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_58 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1181, 1213, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_59 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1213, 1245, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_60 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1245, 1277, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_61 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1277, 1309, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_62 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1309, 1373, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_63 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1373, 1437, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_64 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1437, 1501, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_65 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1501, 1565, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_66 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1565, 1629, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_67 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1629, 1693, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_68 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1693, 1757, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_69 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1757, 1821, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_70 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1821, 1885, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_71 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1885, 1949, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_72 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨1949, 2013, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_73 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨2013, 2077, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_74 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨2077, 2141, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_75 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨2141, 2205, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_76 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨2205, 2269, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_77 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨2269, 2397, 64, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_78 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨2397, 2525, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_79 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨2525, 2653, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_80 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨2653, 2781, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_81 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨2781, 2909, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_82 :
    m9t07p_03bbbba_odBoxOk 7
      ⟨2909, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 7
      48 1
      1245 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 7
      48 1
      8 1 (m9t07p_03bbbba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_59 <|
  hr
private theorem m9t07p_03bbbba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 7
      48 1
      1245 64 m9t07p_03bbbba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od7_82 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_03bbbba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 7
      48 1
      8 1 m9t07p_03bbbba_od7_boxes = true :=
  m9t07p_03bbbba_od7_ok_s0 <|
  m9t07p_03bbbba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
