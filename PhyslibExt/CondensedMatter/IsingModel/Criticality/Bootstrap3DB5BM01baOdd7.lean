/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BM01baCore

/-!
# Mixed Odd Chunk 7 for `[0.51805,0.5184]x[1.38725,1.38775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b5bm_01ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bm_01ba_od7_0 :
    b5bm_01ba_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_1 :
    b5bm_01ba_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_2 :
    b5bm_01ba_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_3 :
    b5bm_01ba_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_4 :
    b5bm_01ba_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_5 :
    b5bm_01ba_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_6 :
    b5bm_01ba_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_7 :
    b5bm_01ba_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_8 :
    b5bm_01ba_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_9 :
    b5bm_01ba_odBoxOk 7
      ⟨137, 138, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_10 :
    b5bm_01ba_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_11 :
    b5bm_01ba_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_12 :
    b5bm_01ba_odBoxOk 7
      ⟨278, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_13 :
    b5bm_01ba_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_14 :
    b5bm_01ba_odBoxOk 7
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_15 :
    b5bm_01ba_odBoxOk 7
      ⟨281, 282, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_16 :
    b5bm_01ba_odBoxOk 7
      ⟨564, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_17 :
    b5bm_01ba_odBoxOk 7
      ⟨565, 566, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_18 :
    b5bm_01ba_odBoxOk 7
      ⟨566, 567, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_19 :
    b5bm_01ba_odBoxOk 7
      ⟨567, 568, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_20 :
    b5bm_01ba_odBoxOk 7
      ⟨568, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_21 :
    b5bm_01ba_odBoxOk 7
      ⟨569, 570, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_22 :
    b5bm_01ba_odBoxOk 7
      ⟨570, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_23 :
    b5bm_01ba_odBoxOk 7
      ⟨571, 573, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_24 :
    b5bm_01ba_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_25 :
    b5bm_01ba_odBoxOk 7
      ⟨575, 577, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_26 :
    b5bm_01ba_odBoxOk 7
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_27 :
    b5bm_01ba_odBoxOk 7
      ⟨579, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_28 :
    b5bm_01ba_odBoxOk 7
      ⟨581, 585, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_29 :
    b5bm_01ba_odBoxOk 7
      ⟨585, 589, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_30 :
    b5bm_01ba_odBoxOk 7
      ⟨589, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_31 :
    b5bm_01ba_odBoxOk 7
      ⟨593, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_32 :
    b5bm_01ba_odBoxOk 7
      ⟨597, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_33 :
    b5bm_01ba_odBoxOk 7
      ⟨601, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_34 :
    b5bm_01ba_odBoxOk 7
      ⟨605, 613, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_35 :
    b5bm_01ba_odBoxOk 7
      ⟨613, 621, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_36 :
    b5bm_01ba_odBoxOk 7
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_37 :
    b5bm_01ba_odBoxOk 7
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_38 :
    b5bm_01ba_odBoxOk 7
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_39 :
    b5bm_01ba_odBoxOk 7
      ⟨645, 653, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_40 :
    b5bm_01ba_odBoxOk 7
      ⟨653, 661, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_41 :
    b5bm_01ba_odBoxOk 7
      ⟨661, 669, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_42 :
    b5bm_01ba_odBoxOk 7
      ⟨669, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_43 :
    b5bm_01ba_odBoxOk 7
      ⟨685, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_44 :
    b5bm_01ba_odBoxOk 7
      ⟨701, 717, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_45 :
    b5bm_01ba_odBoxOk 7
      ⟨717, 733, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_46 :
    b5bm_01ba_odBoxOk 7
      ⟨733, 749, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_47 :
    b5bm_01ba_odBoxOk 7
      ⟨749, 765, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_48 :
    b5bm_01ba_odBoxOk 7
      ⟨765, 781, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_49 :
    b5bm_01ba_odBoxOk 7
      ⟨781, 797, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_50 :
    b5bm_01ba_odBoxOk 7
      ⟨797, 813, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_51 :
    b5bm_01ba_odBoxOk 7
      ⟨813, 829, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_52 :
    b5bm_01ba_odBoxOk 7
      ⟨829, 845, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_53 :
    b5bm_01ba_odBoxOk 7
      ⟨845, 877, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_54 :
    b5bm_01ba_odBoxOk 7
      ⟨877, 909, 64, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_55 :
    b5bm_01ba_odBoxOk 7
      ⟨909, 941, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_56 :
    b5bm_01ba_odBoxOk 7
      ⟨941, 973, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_57 :
    b5bm_01ba_odBoxOk 7
      ⟨973, 1005, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_58 :
    b5bm_01ba_odBoxOk 7
      ⟨1005, 1037, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_59 :
    b5bm_01ba_odBoxOk 7
      ⟨1037, 1069, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_60 :
    b5bm_01ba_odBoxOk 7
      ⟨1069, 1101, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_61 :
    b5bm_01ba_odBoxOk 7
      ⟨1101, 1133, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_62 :
    b5bm_01ba_odBoxOk 7
      ⟨1133, 1165, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_63 :
    b5bm_01ba_odBoxOk 7
      ⟨1165, 1197, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_64 :
    b5bm_01ba_odBoxOk 7
      ⟨1197, 1229, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_65 :
    b5bm_01ba_odBoxOk 7
      ⟨1229, 1261, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_66 :
    b5bm_01ba_odBoxOk 7
      ⟨1261, 1293, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_67 :
    b5bm_01ba_odBoxOk 7
      ⟨1293, 1357, 64, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_68 :
    b5bm_01ba_odBoxOk 7
      ⟨1357, 1421, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_69 :
    b5bm_01ba_odBoxOk 7
      ⟨1421, 1485, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_70 :
    b5bm_01ba_odBoxOk 7
      ⟨1485, 1549, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_71 :
    b5bm_01ba_odBoxOk 7
      ⟨1549, 1613, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_72 :
    b5bm_01ba_odBoxOk 7
      ⟨1613, 1677, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_73 :
    b5bm_01ba_odBoxOk 7
      ⟨1677, 1741, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_74 :
    b5bm_01ba_odBoxOk 7
      ⟨1741, 1805, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_75 :
    b5bm_01ba_odBoxOk 7
      ⟨1805, 1869, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_76 :
    b5bm_01ba_odBoxOk 7
      ⟨1869, 1933, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_77 :
    b5bm_01ba_odBoxOk 7
      ⟨1933, 1997, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_78 :
    b5bm_01ba_odBoxOk 7
      ⟨1997, 2125, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_79 :
    b5bm_01ba_odBoxOk 7
      ⟨2125, 2253, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_80 :
    b5bm_01ba_odBoxOk 7
      ⟨2253, 2381, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_81 :
    b5bm_01ba_odBoxOk 7
      ⟨2381, 2509, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_82 :
    b5bm_01ba_odBoxOk 7
      ⟨2509, 2637, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_83 :
    b5bm_01ba_odBoxOk 7
      ⟨2637, 2765, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_84 :
    b5bm_01ba_odBoxOk 7
      ⟨2765, 2893, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_85 :
    b5bm_01ba_odBoxOk 7
      ⟨2893, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 7
      48 1
      1069 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 7
      48 1
      8 1 (b5bm_01ba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_59 <|
  hr
private theorem b5bm_01ba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 7
      48 1
      1069 64 b5bm_01ba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od7_85 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bm_01ba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 7
      48 1
      8 1 b5bm_01ba_od7_boxes = true :=
  b5bm_01ba_od7_ok_s0 <|
  b5bm_01ba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
