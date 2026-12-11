/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9B5SL07Core

/-!
# Mixed Odd Chunk 7 for `[0.51675,0.517]x[1.379609,1.380313]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9b5sl_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9b5sl_07_od7_0 :
    m9b5sl_07_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_1 :
    m9b5sl_07_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_2 :
    m9b5sl_07_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_3 :
    m9b5sl_07_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_4 :
    m9b5sl_07_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_5 :
    m9b5sl_07_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_6 :
    m9b5sl_07_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_7 :
    m9b5sl_07_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_8 :
    m9b5sl_07_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_9 :
    m9b5sl_07_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_10 :
    m9b5sl_07_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_11 :
    m9b5sl_07_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_12 :
    m9b5sl_07_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_13 :
    m9b5sl_07_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_14 :
    m9b5sl_07_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_15 :
    m9b5sl_07_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_16 :
    m9b5sl_07_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_17 :
    m9b5sl_07_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_18 :
    m9b5sl_07_odBoxOk 7
      ⟨563, 564, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_19 :
    m9b5sl_07_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_20 :
    m9b5sl_07_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_21 :
    m9b5sl_07_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_22 :
    m9b5sl_07_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_23 :
    m9b5sl_07_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_24 :
    m9b5sl_07_odBoxOk 7
      ⟨569, 570, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_25 :
    m9b5sl_07_odBoxOk 7
      ⟨570, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_26 :
    m9b5sl_07_odBoxOk 7
      ⟨571, 573, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_27 :
    m9b5sl_07_odBoxOk 7
      ⟨573, 575, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_28 :
    m9b5sl_07_odBoxOk 7
      ⟨575, 577, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_29 :
    m9b5sl_07_odBoxOk 7
      ⟨577, 579, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_30 :
    m9b5sl_07_odBoxOk 7
      ⟨579, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_31 :
    m9b5sl_07_odBoxOk 7
      ⟨581, 585, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_32 :
    m9b5sl_07_odBoxOk 7
      ⟨585, 589, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_33 :
    m9b5sl_07_odBoxOk 7
      ⟨589, 593, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_34 :
    m9b5sl_07_odBoxOk 7
      ⟨593, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_35 :
    m9b5sl_07_odBoxOk 7
      ⟨597, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_36 :
    m9b5sl_07_odBoxOk 7
      ⟨601, 605, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_37 :
    m9b5sl_07_odBoxOk 7
      ⟨605, 613, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_38 :
    m9b5sl_07_odBoxOk 7
      ⟨613, 621, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_39 :
    m9b5sl_07_odBoxOk 7
      ⟨621, 629, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_40 :
    m9b5sl_07_odBoxOk 7
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_41 :
    m9b5sl_07_odBoxOk 7
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_42 :
    m9b5sl_07_odBoxOk 7
      ⟨645, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_43 :
    m9b5sl_07_odBoxOk 7
      ⟨653, 661, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_44 :
    m9b5sl_07_odBoxOk 7
      ⟨661, 669, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_45 :
    m9b5sl_07_odBoxOk 7
      ⟨669, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_46 :
    m9b5sl_07_odBoxOk 7
      ⟨685, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_47 :
    m9b5sl_07_odBoxOk 7
      ⟨701, 717, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_48 :
    m9b5sl_07_odBoxOk 7
      ⟨717, 733, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_49 :
    m9b5sl_07_odBoxOk 7
      ⟨733, 749, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_50 :
    m9b5sl_07_odBoxOk 7
      ⟨749, 765, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_51 :
    m9b5sl_07_odBoxOk 7
      ⟨765, 781, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_52 :
    m9b5sl_07_odBoxOk 7
      ⟨781, 797, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_53 :
    m9b5sl_07_odBoxOk 7
      ⟨797, 813, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_54 :
    m9b5sl_07_odBoxOk 7
      ⟨813, 829, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_55 :
    m9b5sl_07_odBoxOk 7
      ⟨829, 861, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_56 :
    m9b5sl_07_odBoxOk 7
      ⟨861, 893, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_57 :
    m9b5sl_07_odBoxOk 7
      ⟨893, 925, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_58 :
    m9b5sl_07_odBoxOk 7
      ⟨925, 957, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_59 :
    m9b5sl_07_odBoxOk 7
      ⟨957, 989, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_60 :
    m9b5sl_07_odBoxOk 7
      ⟨989, 1021, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_61 :
    m9b5sl_07_odBoxOk 7
      ⟨1021, 1053, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_62 :
    m9b5sl_07_odBoxOk 7
      ⟨1053, 1085, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_63 :
    m9b5sl_07_odBoxOk 7
      ⟨1085, 1117, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_64 :
    m9b5sl_07_odBoxOk 7
      ⟨1117, 1149, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_65 :
    m9b5sl_07_odBoxOk 7
      ⟨1149, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_66 :
    m9b5sl_07_odBoxOk 7
      ⟨1181, 1213, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_67 :
    m9b5sl_07_odBoxOk 7
      ⟨1213, 1245, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_68 :
    m9b5sl_07_odBoxOk 7
      ⟨1245, 1309, 64, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_69 :
    m9b5sl_07_odBoxOk 7
      ⟨1309, 1373, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_70 :
    m9b5sl_07_odBoxOk 7
      ⟨1373, 1437, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_71 :
    m9b5sl_07_odBoxOk 7
      ⟨1437, 1501, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_72 :
    m9b5sl_07_odBoxOk 7
      ⟨1501, 1565, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_73 :
    m9b5sl_07_odBoxOk 7
      ⟨1565, 1629, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_74 :
    m9b5sl_07_odBoxOk 7
      ⟨1629, 1693, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_75 :
    m9b5sl_07_odBoxOk 7
      ⟨1693, 1757, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_76 :
    m9b5sl_07_odBoxOk 7
      ⟨1757, 1821, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_77 :
    m9b5sl_07_odBoxOk 7
      ⟨1821, 1885, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_78 :
    m9b5sl_07_odBoxOk 7
      ⟨1885, 1949, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_79 :
    m9b5sl_07_odBoxOk 7
      ⟨1949, 2077, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_80 :
    m9b5sl_07_odBoxOk 7
      ⟨2077, 2205, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_81 :
    m9b5sl_07_odBoxOk 7
      ⟨2205, 2333, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_82 :
    m9b5sl_07_odBoxOk 7
      ⟨2333, 2461, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_83 :
    m9b5sl_07_odBoxOk 7
      ⟨2461, 2589, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_84 :
    m9b5sl_07_odBoxOk 7
      ⟨2589, 2717, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_85 :
    m9b5sl_07_odBoxOk 7
      ⟨2717, 2845, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_86 :
    m9b5sl_07_odBoxOk 7
      ⟨2845, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_07_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_07_pPos m9b5sl_07_pNeg m9b5sl_07_pPosCol m9b5sl_07_pNegCol
      33072 33088 88295 88340 64000 7
      48 1
      989 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_07_pPos m9b5sl_07_pNeg m9b5sl_07_pPosCol m9b5sl_07_pNegCol
      33072 33088 88295 88340 64000 7
      48 1
      8 1 (m9b5sl_07_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_59 <|
  hr
private theorem m9b5sl_07_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_07_pPos m9b5sl_07_pNeg m9b5sl_07_pPosCol m9b5sl_07_pNegCol
      33072 33088 88295 88340 64000 7
      48 1
      989 64 m9b5sl_07_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_07_od7_86 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9b5sl_07_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_07_pPos m9b5sl_07_pNeg m9b5sl_07_pPosCol m9b5sl_07_pNegCol
      33072 33088 88295 88340 64000 7
      48 1
      8 1 m9b5sl_07_od7_boxes = true :=
  m9b5sl_07_od7_ok_s0 <|
  m9b5sl_07_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
