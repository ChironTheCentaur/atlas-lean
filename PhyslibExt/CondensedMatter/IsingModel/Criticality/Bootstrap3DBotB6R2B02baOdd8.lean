/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B02baCore

/-!
# Mixed Odd Chunk 8 for `[0.518225,0.5184]x[1.3975,1.39775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6r2b_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_02ba_od8_0 :
    b6r2b_02ba_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_1 :
    b6r2b_02ba_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_2 :
    b6r2b_02ba_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_3 :
    b6r2b_02ba_odBoxOk 8
      ⟨75, 76, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_4 :
    b6r2b_02ba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_5 :
    b6r2b_02ba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_6 :
    b6r2b_02ba_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_7 :
    b6r2b_02ba_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_8 :
    b6r2b_02ba_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_9 :
    b6r2b_02ba_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_10 :
    b6r2b_02ba_odBoxOk 8
      ⟨158, 159, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_11 :
    b6r2b_02ba_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_12 :
    b6r2b_02ba_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_13 :
    b6r2b_02ba_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_14 :
    b6r2b_02ba_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_15 :
    b6r2b_02ba_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_16 :
    b6r2b_02ba_odBoxOk 8
      ⟨323, 324, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_17 :
    b6r2b_02ba_odBoxOk 8
      ⟨648, 649, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_18 :
    b6r2b_02ba_odBoxOk 8
      ⟨649, 650, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_19 :
    b6r2b_02ba_odBoxOk 8
      ⟨650, 651, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_20 :
    b6r2b_02ba_odBoxOk 8
      ⟨1302, 1303, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_21 :
    b6r2b_02ba_odBoxOk 8
      ⟨1303, 1304, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_22 :
    b6r2b_02ba_odBoxOk 8
      ⟨1304, 1305, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_23 :
    b6r2b_02ba_odBoxOk 8
      ⟨1305, 1306, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_24 :
    b6r2b_02ba_odBoxOk 8
      ⟨1306, 1307, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_25 :
    b6r2b_02ba_odBoxOk 8
      ⟨1307, 1308, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_26 :
    b6r2b_02ba_odBoxOk 8
      ⟨1308, 1309, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_27 :
    b6r2b_02ba_odBoxOk 8
      ⟨1309, 1310, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_28 :
    b6r2b_02ba_odBoxOk 8
      ⟨655, 656, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_29 :
    b6r2b_02ba_odBoxOk 8
      ⟨656, 657, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_30 :
    b6r2b_02ba_odBoxOk 8
      ⟨657, 658, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_31 :
    b6r2b_02ba_odBoxOk 8
      ⟨658, 659, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_32 :
    b6r2b_02ba_odBoxOk 8
      ⟨659, 661, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_33 :
    b6r2b_02ba_odBoxOk 8
      ⟨661, 663, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_34 :
    b6r2b_02ba_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_35 :
    b6r2b_02ba_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_36 :
    b6r2b_02ba_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_37 :
    b6r2b_02ba_odBoxOk 8
      ⟨669, 673, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_38 :
    b6r2b_02ba_odBoxOk 8
      ⟨673, 677, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_39 :
    b6r2b_02ba_odBoxOk 8
      ⟨677, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_40 :
    b6r2b_02ba_odBoxOk 8
      ⟨681, 685, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_41 :
    b6r2b_02ba_odBoxOk 8
      ⟨685, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_42 :
    b6r2b_02ba_odBoxOk 8
      ⟨689, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_43 :
    b6r2b_02ba_odBoxOk 8
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_44 :
    b6r2b_02ba_odBoxOk 8
      ⟨697, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_45 :
    b6r2b_02ba_odBoxOk 8
      ⟨701, 709, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_46 :
    b6r2b_02ba_odBoxOk 8
      ⟨709, 717, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_47 :
    b6r2b_02ba_odBoxOk 8
      ⟨717, 725, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_48 :
    b6r2b_02ba_odBoxOk 8
      ⟨725, 733, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_49 :
    b6r2b_02ba_odBoxOk 8
      ⟨733, 741, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_50 :
    b6r2b_02ba_odBoxOk 8
      ⟨741, 749, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_51 :
    b6r2b_02ba_odBoxOk 8
      ⟨749, 757, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_52 :
    b6r2b_02ba_odBoxOk 8
      ⟨757, 765, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_53 :
    b6r2b_02ba_odBoxOk 8
      ⟨765, 773, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_54 :
    b6r2b_02ba_odBoxOk 8
      ⟨773, 781, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_55 :
    b6r2b_02ba_odBoxOk 8
      ⟨781, 789, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_56 :
    b6r2b_02ba_odBoxOk 8
      ⟨789, 797, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_57 :
    b6r2b_02ba_odBoxOk 8
      ⟨797, 805, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_58 :
    b6r2b_02ba_odBoxOk 8
      ⟨805, 821, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_59 :
    b6r2b_02ba_odBoxOk 8
      ⟨821, 837, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_60 :
    b6r2b_02ba_odBoxOk 8
      ⟨837, 853, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_61 :
    b6r2b_02ba_odBoxOk 8
      ⟨853, 869, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_62 :
    b6r2b_02ba_odBoxOk 8
      ⟨869, 885, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_63 :
    b6r2b_02ba_odBoxOk 8
      ⟨885, 901, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_64 :
    b6r2b_02ba_odBoxOk 8
      ⟨901, 917, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_65 :
    b6r2b_02ba_odBoxOk 8
      ⟨917, 933, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_66 :
    b6r2b_02ba_odBoxOk 8
      ⟨933, 949, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_67 :
    b6r2b_02ba_odBoxOk 8
      ⟨949, 965, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_68 :
    b6r2b_02ba_odBoxOk 8
      ⟨965, 981, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_69 :
    b6r2b_02ba_odBoxOk 8
      ⟨981, 1013, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_70 :
    b6r2b_02ba_odBoxOk 8
      ⟨1013, 1045, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_71 :
    b6r2b_02ba_odBoxOk 8
      ⟨1045, 1077, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_72 :
    b6r2b_02ba_odBoxOk 8
      ⟨1077, 1109, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_73 :
    b6r2b_02ba_odBoxOk 8
      ⟨1109, 1141, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_74 :
    b6r2b_02ba_odBoxOk 8
      ⟨1141, 1173, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_75 :
    b6r2b_02ba_odBoxOk 8
      ⟨1173, 1205, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_76 :
    b6r2b_02ba_odBoxOk 8
      ⟨1205, 1237, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_77 :
    b6r2b_02ba_odBoxOk 8
      ⟨1237, 1269, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_78 :
    b6r2b_02ba_odBoxOk 8
      ⟨1269, 1333, 64, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_79 :
    b6r2b_02ba_odBoxOk 8
      ⟨1333, 1397, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_80 :
    b6r2b_02ba_odBoxOk 8
      ⟨1397, 1461, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_81 :
    b6r2b_02ba_odBoxOk 8
      ⟨1461, 1525, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_82 :
    b6r2b_02ba_odBoxOk 8
      ⟨1525, 1589, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_83 :
    b6r2b_02ba_odBoxOk 8
      ⟨1589, 1653, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_84 :
    b6r2b_02ba_odBoxOk 8
      ⟨1653, 1717, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_85 :
    b6r2b_02ba_odBoxOk 8
      ⟨1717, 1781, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_86 :
    b6r2b_02ba_odBoxOk 8
      ⟨1781, 1845, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_87 :
    b6r2b_02ba_odBoxOk 8
      ⟨1845, 1909, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_88 :
    b6r2b_02ba_odBoxOk 8
      ⟨1909, 2037, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_89 :
    b6r2b_02ba_odBoxOk 8
      ⟨2037, 2165, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_90 :
    b6r2b_02ba_odBoxOk 8
      ⟨2165, 2293, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_91 :
    b6r2b_02ba_odBoxOk 8
      ⟨2293, 2421, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_92 :
    b6r2b_02ba_odBoxOk 8
      ⟨2421, 2549, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_93 :
    b6r2b_02ba_odBoxOk 8
      ⟨2549, 2677, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_94 :
    b6r2b_02ba_odBoxOk 8
      ⟨2677, 2805, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_95 :
    b6r2b_02ba_odBoxOk 8
      ⟨2805, 2933, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_96 :
    b6r2b_02ba_odBoxOk 8
      ⟨2933, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02ba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 8
      48 1
      837 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 8
      48 1
      9 1 (b6r2b_02ba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_59 <|
  hr
private theorem b6r2b_02ba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 8
      48 1
      837 64 b6r2b_02ba_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02ba_od8_96 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2b_02ba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02ba_pPos b6r2b_02ba_pNeg b6r2b_02ba_pPosCol b6r2b_02ba_pNegCol
      20729 20736 55900 55910 40000 8
      48 1
      9 1 b6r2b_02ba_od8_boxes = true :=
  b6r2b_02ba_od8_ok_s0 <|
  b6r2b_02ba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
