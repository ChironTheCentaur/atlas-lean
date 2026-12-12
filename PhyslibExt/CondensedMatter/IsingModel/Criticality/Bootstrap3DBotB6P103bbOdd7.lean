/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P103bbCore

/-!
# Mixed Odd Chunk 7 for `[0.518225,0.5184]x[1.394,1.3945]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6p1_03bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1_03bb_od7_0 :
    b6p1_03bb_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_1 :
    b6p1_03bb_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_2 :
    b6p1_03bb_odBoxOk 7
      ⟨66, 67, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_3 :
    b6p1_03bb_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_4 :
    b6p1_03bb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_5 :
    b6p1_03bb_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_6 :
    b6p1_03bb_odBoxOk 7
      ⟨137, 138, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_7 :
    b6p1_03bb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_8 :
    b6p1_03bb_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_9 :
    b6p1_03bb_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_10 :
    b6p1_03bb_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_11 :
    b6p1_03bb_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_12 :
    b6p1_03bb_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_13 :
    b6p1_03bb_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_14 :
    b6p1_03bb_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_15 :
    b6p1_03bb_odBoxOk 7
      ⟨1130, 1131, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_16 :
    b6p1_03bb_odBoxOk 7
      ⟨1131, 1132, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_17 :
    b6p1_03bb_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_18 :
    b6p1_03bb_odBoxOk 7
      ⟨1133, 1134, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_19 :
    b6p1_03bb_odBoxOk 7
      ⟨1134, 1135, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_20 :
    b6p1_03bb_odBoxOk 7
      ⟨1135, 1136, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_21 :
    b6p1_03bb_odBoxOk 7
      ⟨568, 569, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_22 :
    b6p1_03bb_odBoxOk 7
      ⟨569, 570, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_23 :
    b6p1_03bb_odBoxOk 7
      ⟨570, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_24 :
    b6p1_03bb_odBoxOk 7
      ⟨571, 573, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_25 :
    b6p1_03bb_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_26 :
    b6p1_03bb_odBoxOk 7
      ⟨575, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_27 :
    b6p1_03bb_odBoxOk 7
      ⟨577, 581, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_28 :
    b6p1_03bb_odBoxOk 7
      ⟨581, 585, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_29 :
    b6p1_03bb_odBoxOk 7
      ⟨585, 589, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_30 :
    b6p1_03bb_odBoxOk 7
      ⟨589, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_31 :
    b6p1_03bb_odBoxOk 7
      ⟨593, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_32 :
    b6p1_03bb_odBoxOk 7
      ⟨597, 605, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_33 :
    b6p1_03bb_odBoxOk 7
      ⟨605, 613, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_34 :
    b6p1_03bb_odBoxOk 7
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_35 :
    b6p1_03bb_odBoxOk 7
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_36 :
    b6p1_03bb_odBoxOk 7
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_37 :
    b6p1_03bb_odBoxOk 7
      ⟨637, 645, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_38 :
    b6p1_03bb_odBoxOk 7
      ⟨645, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_39 :
    b6p1_03bb_odBoxOk 7
      ⟨661, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_40 :
    b6p1_03bb_odBoxOk 7
      ⟨677, 693, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_41 :
    b6p1_03bb_odBoxOk 7
      ⟨693, 709, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_42 :
    b6p1_03bb_odBoxOk 7
      ⟨709, 725, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_43 :
    b6p1_03bb_odBoxOk 7
      ⟨725, 741, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_44 :
    b6p1_03bb_odBoxOk 7
      ⟨741, 757, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_45 :
    b6p1_03bb_odBoxOk 7
      ⟨757, 773, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_46 :
    b6p1_03bb_odBoxOk 7
      ⟨773, 789, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_47 :
    b6p1_03bb_odBoxOk 7
      ⟨789, 821, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_48 :
    b6p1_03bb_odBoxOk 7
      ⟨821, 853, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_49 :
    b6p1_03bb_odBoxOk 7
      ⟨853, 885, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_50 :
    b6p1_03bb_odBoxOk 7
      ⟨885, 917, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_51 :
    b6p1_03bb_odBoxOk 7
      ⟨917, 949, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_52 :
    b6p1_03bb_odBoxOk 7
      ⟨949, 981, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_53 :
    b6p1_03bb_odBoxOk 7
      ⟨981, 1013, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_54 :
    b6p1_03bb_odBoxOk 7
      ⟨1013, 1045, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_55 :
    b6p1_03bb_odBoxOk 7
      ⟨1045, 1077, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_56 :
    b6p1_03bb_odBoxOk 7
      ⟨1077, 1109, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_57 :
    b6p1_03bb_odBoxOk 7
      ⟨1109, 1141, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_58 :
    b6p1_03bb_odBoxOk 7
      ⟨1141, 1173, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_59 :
    b6p1_03bb_odBoxOk 7
      ⟨1173, 1205, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_60 :
    b6p1_03bb_odBoxOk 7
      ⟨1205, 1269, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_61 :
    b6p1_03bb_odBoxOk 7
      ⟨1269, 1333, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_62 :
    b6p1_03bb_odBoxOk 7
      ⟨1333, 1397, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_63 :
    b6p1_03bb_odBoxOk 7
      ⟨1397, 1461, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_64 :
    b6p1_03bb_odBoxOk 7
      ⟨1461, 1525, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_65 :
    b6p1_03bb_odBoxOk 7
      ⟨1525, 1589, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_66 :
    b6p1_03bb_odBoxOk 7
      ⟨1589, 1653, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_67 :
    b6p1_03bb_odBoxOk 7
      ⟨1653, 1717, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_68 :
    b6p1_03bb_odBoxOk 7
      ⟨1717, 1781, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_69 :
    b6p1_03bb_odBoxOk 7
      ⟨1781, 1845, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_70 :
    b6p1_03bb_odBoxOk 7
      ⟨1845, 1909, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_71 :
    b6p1_03bb_odBoxOk 7
      ⟨1909, 2037, 64, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_72 :
    b6p1_03bb_odBoxOk 7
      ⟨2037, 2165, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_73 :
    b6p1_03bb_odBoxOk 7
      ⟨2165, 2293, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_74 :
    b6p1_03bb_odBoxOk 7
      ⟨2293, 2421, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_75 :
    b6p1_03bb_odBoxOk 7
      ⟨2421, 2549, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_76 :
    b6p1_03bb_odBoxOk 7
      ⟨2549, 2677, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_77 :
    b6p1_03bb_odBoxOk 7
      ⟨2677, 2805, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_78 :
    b6p1_03bb_odBoxOk 7
      ⟨2805, 2933, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_03bb_od7_79 :
    b6p1_03bb_odBoxOk 7
      ⟨2933, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6p1_03bb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_03bb_pPos b6p1_03bb_pNeg b6p1_03bb_pPosCol b6p1_03bb_pNegCol
      20729 20736 55760 55780 40000 7
      48 1 8 1 b6p1_03bb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_03bb_od7_79 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
