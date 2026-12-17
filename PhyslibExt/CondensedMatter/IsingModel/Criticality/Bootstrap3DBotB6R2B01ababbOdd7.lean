/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B01ababbCore

/-!
# Mixed Odd Chunk 7 for `[0.517744,0.517787]x[1.398375,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6r2b_01ababb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_01ababb_od7_0 :
    b6r2b_01ababb_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_1 :
    b6r2b_01ababb_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_2 :
    b6r2b_01ababb_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_3 :
    b6r2b_01ababb_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_4 :
    b6r2b_01ababb_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_5 :
    b6r2b_01ababb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_6 :
    b6r2b_01ababb_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_7 :
    b6r2b_01ababb_odBoxOk 7
      ⟨137, 138, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_8 :
    b6r2b_01ababb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_9 :
    b6r2b_01ababb_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_10 :
    b6r2b_01ababb_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_11 :
    b6r2b_01ababb_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_12 :
    b6r2b_01ababb_odBoxOk 7
      ⟨280, 281, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_13 :
    b6r2b_01ababb_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_14 :
    b6r2b_01ababb_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_15 :
    b6r2b_01ababb_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_16 :
    b6r2b_01ababb_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_17 :
    b6r2b_01ababb_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_18 :
    b6r2b_01ababb_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_19 :
    b6r2b_01ababb_odBoxOk 7
      ⟨568, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_20 :
    b6r2b_01ababb_odBoxOk 7
      ⟨569, 571, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_21 :
    b6r2b_01ababb_odBoxOk 7
      ⟨571, 573, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_22 :
    b6r2b_01ababb_odBoxOk 7
      ⟨573, 575, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_23 :
    b6r2b_01ababb_odBoxOk 7
      ⟨575, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_24 :
    b6r2b_01ababb_odBoxOk 7
      ⟨577, 581, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_25 :
    b6r2b_01ababb_odBoxOk 7
      ⟨581, 585, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_26 :
    b6r2b_01ababb_odBoxOk 7
      ⟨585, 589, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_27 :
    b6r2b_01ababb_odBoxOk 7
      ⟨589, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_28 :
    b6r2b_01ababb_odBoxOk 7
      ⟨593, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_29 :
    b6r2b_01ababb_odBoxOk 7
      ⟨597, 605, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_30 :
    b6r2b_01ababb_odBoxOk 7
      ⟨605, 613, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_31 :
    b6r2b_01ababb_odBoxOk 7
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_32 :
    b6r2b_01ababb_odBoxOk 7
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_33 :
    b6r2b_01ababb_odBoxOk 7
      ⟨629, 637, 64, 39, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_34 :
    b6r2b_01ababb_odBoxOk 7
      ⟨637, 645, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_35 :
    b6r2b_01ababb_odBoxOk 7
      ⟨645, 653, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_36 :
    b6r2b_01ababb_odBoxOk 7
      ⟨653, 669, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_37 :
    b6r2b_01ababb_odBoxOk 7
      ⟨669, 685, 64, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_38 :
    b6r2b_01ababb_odBoxOk 7
      ⟨685, 701, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_39 :
    b6r2b_01ababb_odBoxOk 7
      ⟨701, 717, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_40 :
    b6r2b_01ababb_odBoxOk 7
      ⟨717, 733, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_41 :
    b6r2b_01ababb_odBoxOk 7
      ⟨733, 749, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_42 :
    b6r2b_01ababb_odBoxOk 7
      ⟨749, 765, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_43 :
    b6r2b_01ababb_odBoxOk 7
      ⟨765, 781, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_44 :
    b6r2b_01ababb_odBoxOk 7
      ⟨781, 797, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_45 :
    b6r2b_01ababb_odBoxOk 7
      ⟨797, 813, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_46 :
    b6r2b_01ababb_odBoxOk 7
      ⟨813, 845, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_47 :
    b6r2b_01ababb_odBoxOk 7
      ⟨845, 877, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_48 :
    b6r2b_01ababb_odBoxOk 7
      ⟨877, 909, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_49 :
    b6r2b_01ababb_odBoxOk 7
      ⟨909, 941, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_50 :
    b6r2b_01ababb_odBoxOk 7
      ⟨941, 973, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_51 :
    b6r2b_01ababb_odBoxOk 7
      ⟨973, 1005, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_52 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1005, 1037, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_53 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1037, 1069, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_54 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1069, 1101, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_55 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1101, 1133, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_56 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1133, 1165, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_57 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1165, 1197, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_58 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1197, 1229, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_59 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1229, 1261, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_60 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1261, 1293, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_61 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1293, 1357, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_62 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1357, 1421, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_63 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1421, 1485, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_64 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1485, 1549, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_65 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1549, 1613, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_66 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1613, 1677, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_67 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1677, 1741, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_68 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1741, 1805, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_69 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1805, 1869, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_70 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1869, 1933, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_71 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1933, 1997, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_72 :
    b6r2b_01ababb_odBoxOk 7
      ⟨1997, 2061, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_73 :
    b6r2b_01ababb_odBoxOk 7
      ⟨2061, 2189, 64, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_74 :
    b6r2b_01ababb_odBoxOk 7
      ⟨2189, 2317, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_75 :
    b6r2b_01ababb_odBoxOk 7
      ⟨2317, 2445, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_76 :
    b6r2b_01ababb_odBoxOk 7
      ⟨2445, 2573, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_77 :
    b6r2b_01ababb_odBoxOk 7
      ⟨2573, 2701, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_78 :
    b6r2b_01ababb_odBoxOk 7
      ⟨2701, 2829, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_79 :
    b6r2b_01ababb_odBoxOk 7
      ⟨5658, 5901, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_80 :
    b6r2b_01ababb_odBoxOk 7
      ⟨5901, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 7
      48 1
      1261 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 7
      48 1
      8 1 (b6r2b_01ababb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_59 <|
  hr
private theorem b6r2b_01ababb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 7
      48 1
      1261 64 b6r2b_01ababb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od7_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2b_01ababb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 7
      48 1
      8 1 b6r2b_01ababb_od7_boxes = true :=
  b6r2b_01ababb_od7_ok_s0 <|
  b6r2b_01ababb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
