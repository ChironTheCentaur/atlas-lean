/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2aCore

/-!
# Single Spin Chunk 4 for `[0.502625, 0.5028125] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS1rem2a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem2a_sp10_0 :
    ltS1rem2a_boxOk 10 ⟨1408, 1409, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_1 :
    ltS1rem2a_boxOk 10 ⟨1409, 1410, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_2 :
    ltS1rem2a_boxOk 10 ⟨705, 706, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_3 :
    ltS1rem2a_boxOk 10 ⟨706, 707, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_4 :
    ltS1rem2a_boxOk 10 ⟨707, 708, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_5 :
    ltS1rem2a_boxOk 10 ⟨708, 709, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_6 :
    ltS1rem2a_boxOk 10 ⟨709, 711, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_7 :
    ltS1rem2a_boxOk 10 ⟨711, 713, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_8 :
    ltS1rem2a_boxOk 10 ⟨713, 715, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_9 :
    ltS1rem2a_boxOk 10 ⟨715, 717, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_10 :
    ltS1rem2a_boxOk 10 ⟨717, 719, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_11 :
    ltS1rem2a_boxOk 10 ⟨719, 721, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_12 :
    ltS1rem2a_boxOk 10 ⟨721, 723, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_13 :
    ltS1rem2a_boxOk 10 ⟨723, 725, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_14 :
    ltS1rem2a_boxOk 10 ⟨725, 727, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_15 :
    ltS1rem2a_boxOk 10 ⟨727, 729, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_16 :
    ltS1rem2a_boxOk 10 ⟨729, 733, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_17 :
    ltS1rem2a_boxOk 10 ⟨733, 737, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_18 :
    ltS1rem2a_boxOk 10 ⟨737, 741, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_19 :
    ltS1rem2a_boxOk 10 ⟨741, 745, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_20 :
    ltS1rem2a_boxOk 10 ⟨745, 749, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_21 :
    ltS1rem2a_boxOk 10 ⟨749, 753, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_22 :
    ltS1rem2a_boxOk 10 ⟨753, 757, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_23 :
    ltS1rem2a_boxOk 10 ⟨757, 761, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_24 :
    ltS1rem2a_boxOk 10 ⟨761, 765, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_25 :
    ltS1rem2a_boxOk 10 ⟨765, 769, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_26 :
    ltS1rem2a_boxOk 10 ⟨769, 773, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_27 :
    ltS1rem2a_boxOk 10 ⟨773, 777, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_28 :
    ltS1rem2a_boxOk 10 ⟨777, 781, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_29 :
    ltS1rem2a_boxOk 10 ⟨781, 789, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_30 :
    ltS1rem2a_boxOk 10 ⟨789, 797, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_31 :
    ltS1rem2a_boxOk 10 ⟨797, 805, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_32 :
    ltS1rem2a_boxOk 10 ⟨805, 813, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_33 :
    ltS1rem2a_boxOk 10 ⟨813, 821, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_34 :
    ltS1rem2a_boxOk 10 ⟨821, 829, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_35 :
    ltS1rem2a_boxOk 10 ⟨829, 837, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_36 :
    ltS1rem2a_boxOk 10 ⟨837, 845, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_37 :
    ltS1rem2a_boxOk 10 ⟨845, 853, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_38 :
    ltS1rem2a_boxOk 10 ⟨853, 861, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_39 :
    ltS1rem2a_boxOk 10 ⟨861, 869, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_40 :
    ltS1rem2a_boxOk 10 ⟨869, 877, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_41 :
    ltS1rem2a_boxOk 10 ⟨877, 885, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_42 :
    ltS1rem2a_boxOk 10 ⟨885, 893, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_43 :
    ltS1rem2a_boxOk 10 ⟨893, 901, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_44 :
    ltS1rem2a_boxOk 10 ⟨901, 917, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_45 :
    ltS1rem2a_boxOk 10 ⟨917, 933, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_46 :
    ltS1rem2a_boxOk 10 ⟨933, 949, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_47 :
    ltS1rem2a_boxOk 10 ⟨949, 965, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_48 :
    ltS1rem2a_boxOk 10 ⟨965, 981, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_49 :
    ltS1rem2a_boxOk 10 ⟨981, 997, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_50 :
    ltS1rem2a_boxOk 10 ⟨997, 1013, 64, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_51 :
    ltS1rem2a_boxOk 10 ⟨1013, 1029, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_52 :
    ltS1rem2a_boxOk 10 ⟨1029, 1045, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_53 :
    ltS1rem2a_boxOk 10 ⟨1045, 1061, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_54 :
    ltS1rem2a_boxOk 10 ⟨1061, 1077, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_55 :
    ltS1rem2a_boxOk 10 ⟨1077, 1093, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_56 :
    ltS1rem2a_boxOk 10 ⟨1093, 1125, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_57 :
    ltS1rem2a_boxOk 10 ⟨1125, 1157, 64, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_58 :
    ltS1rem2a_boxOk 10 ⟨1157, 1189, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_59 :
    ltS1rem2a_boxOk 10 ⟨1189, 1221, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_60 :
    ltS1rem2a_boxOk 10 ⟨1221, 1253, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_61 :
    ltS1rem2a_boxOk 10 ⟨1253, 1285, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_62 :
    ltS1rem2a_boxOk 10 ⟨1285, 1317, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_63 :
    ltS1rem2a_boxOk 10 ⟨1317, 1349, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_64 :
    ltS1rem2a_boxOk 10 ⟨1349, 1381, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_65 :
    ltS1rem2a_boxOk 10 ⟨1381, 1413, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_66 :
    ltS1rem2a_boxOk 10 ⟨1413, 1445, 64, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_67 :
    ltS1rem2a_boxOk 10 ⟨1445, 1509, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_68 :
    ltS1rem2a_boxOk 10 ⟨1509, 1573, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_69 :
    ltS1rem2a_boxOk 10 ⟨1573, 1637, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_70 :
    ltS1rem2a_boxOk 10 ⟨1637, 1701, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_71 :
    ltS1rem2a_boxOk 10 ⟨1701, 1765, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_72 :
    ltS1rem2a_boxOk 10 ⟨1765, 1829, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_73 :
    ltS1rem2a_boxOk 10 ⟨1829, 1893, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_74 :
    ltS1rem2a_boxOk 10 ⟨1893, 1957, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_75 :
    ltS1rem2a_boxOk 10 ⟨1957, 2021, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_76 :
    ltS1rem2a_boxOk 10 ⟨2021, 2149, 64, 15, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_77 :
    ltS1rem2a_boxOk 10 ⟨2149, 2277, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_78 :
    ltS1rem2a_boxOk 10 ⟨2277, 2405, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_79 :
    ltS1rem2a_boxOk 10 ⟨2405, 2533, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_80 :
    ltS1rem2a_boxOk 10 ⟨2533, 2661, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_81 :
    ltS1rem2a_boxOk 10 ⟨2661, 2789, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_82 :
    ltS1rem2a_boxOk 10 ⟨2789, 2917, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_83 :
    ltS1rem2a_boxOk 10 ⟨2917, 3045, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_84 :
    ltS1rem2a_boxOk 10 ⟨3045, 3173, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_85 :
    ltS1rem2a_boxOk 10 ⟨3173, 3429, 64, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_86 :
    ltS1rem2a_boxOk 10 ⟨6858, 7269, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_87 :
    ltS1rem2a_boxOk 10 ⟨7269, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      10 60 1
      1221 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      10 60 1
      11 1 (ltS1rem2a_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_59 <|
  hr
private theorem ltS1rem2a_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      10 60 1
      1221 64 ltS1rem2a_sp10_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp10_87 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem2a_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      10 60 1
      11 1 ltS1rem2a_sp10_boxes = true :=
  ltS1rem2a_sp10_ok_s0 <|
  ltS1rem2a_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
