/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem0Core

/-!
# Single Spin Chunk 4 for `[0.501828125, 0.50225] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS1rem0` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem0_sp10_0 :
    ltS1rem0_boxOk 10 ⟨704, 705, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_1 :
    ltS1rem0_boxOk 10 ⟨705, 706, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_2 :
    ltS1rem0_boxOk 10 ⟨706, 707, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_3 :
    ltS1rem0_boxOk 10 ⟨707, 708, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_4 :
    ltS1rem0_boxOk 10 ⟨708, 709, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_5 :
    ltS1rem0_boxOk 10 ⟨709, 711, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_6 :
    ltS1rem0_boxOk 10 ⟨711, 713, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_7 :
    ltS1rem0_boxOk 10 ⟨713, 715, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_8 :
    ltS1rem0_boxOk 10 ⟨715, 717, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_9 :
    ltS1rem0_boxOk 10 ⟨717, 719, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_10 :
    ltS1rem0_boxOk 10 ⟨719, 721, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_11 :
    ltS1rem0_boxOk 10 ⟨721, 723, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_12 :
    ltS1rem0_boxOk 10 ⟨723, 725, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_13 :
    ltS1rem0_boxOk 10 ⟨725, 727, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_14 :
    ltS1rem0_boxOk 10 ⟨727, 731, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_15 :
    ltS1rem0_boxOk 10 ⟨731, 735, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_16 :
    ltS1rem0_boxOk 10 ⟨735, 739, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_17 :
    ltS1rem0_boxOk 10 ⟨739, 743, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_18 :
    ltS1rem0_boxOk 10 ⟨743, 747, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_19 :
    ltS1rem0_boxOk 10 ⟨747, 751, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_20 :
    ltS1rem0_boxOk 10 ⟨751, 755, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_21 :
    ltS1rem0_boxOk 10 ⟨755, 759, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_22 :
    ltS1rem0_boxOk 10 ⟨759, 763, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_23 :
    ltS1rem0_boxOk 10 ⟨763, 767, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_24 :
    ltS1rem0_boxOk 10 ⟨767, 771, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_25 :
    ltS1rem0_boxOk 10 ⟨771, 775, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_26 :
    ltS1rem0_boxOk 10 ⟨775, 779, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_27 :
    ltS1rem0_boxOk 10 ⟨779, 783, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_28 :
    ltS1rem0_boxOk 10 ⟨783, 791, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_29 :
    ltS1rem0_boxOk 10 ⟨791, 799, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_30 :
    ltS1rem0_boxOk 10 ⟨799, 807, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_31 :
    ltS1rem0_boxOk 10 ⟨807, 815, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_32 :
    ltS1rem0_boxOk 10 ⟨815, 823, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_33 :
    ltS1rem0_boxOk 10 ⟨823, 831, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_34 :
    ltS1rem0_boxOk 10 ⟨831, 839, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_35 :
    ltS1rem0_boxOk 10 ⟨839, 847, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_36 :
    ltS1rem0_boxOk 10 ⟨847, 855, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_37 :
    ltS1rem0_boxOk 10 ⟨855, 863, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_38 :
    ltS1rem0_boxOk 10 ⟨863, 871, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_39 :
    ltS1rem0_boxOk 10 ⟨871, 879, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_40 :
    ltS1rem0_boxOk 10 ⟨879, 887, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_41 :
    ltS1rem0_boxOk 10 ⟨887, 895, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_42 :
    ltS1rem0_boxOk 10 ⟨895, 903, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_43 :
    ltS1rem0_boxOk 10 ⟨903, 919, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_44 :
    ltS1rem0_boxOk 10 ⟨919, 935, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_45 :
    ltS1rem0_boxOk 10 ⟨935, 951, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_46 :
    ltS1rem0_boxOk 10 ⟨951, 967, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_47 :
    ltS1rem0_boxOk 10 ⟨967, 983, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_48 :
    ltS1rem0_boxOk 10 ⟨983, 999, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_49 :
    ltS1rem0_boxOk 10 ⟨999, 1015, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_50 :
    ltS1rem0_boxOk 10 ⟨1015, 1031, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_51 :
    ltS1rem0_boxOk 10 ⟨1031, 1047, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_52 :
    ltS1rem0_boxOk 10 ⟨1047, 1063, 64, 22, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_53 :
    ltS1rem0_boxOk 10 ⟨1063, 1079, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_54 :
    ltS1rem0_boxOk 10 ⟨1079, 1095, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_55 :
    ltS1rem0_boxOk 10 ⟨1095, 1127, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_56 :
    ltS1rem0_boxOk 10 ⟨1127, 1159, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_57 :
    ltS1rem0_boxOk 10 ⟨1159, 1191, 64, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_58 :
    ltS1rem0_boxOk 10 ⟨1191, 1223, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_59 :
    ltS1rem0_boxOk 10 ⟨1223, 1255, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_60 :
    ltS1rem0_boxOk 10 ⟨1255, 1287, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_61 :
    ltS1rem0_boxOk 10 ⟨1287, 1319, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_62 :
    ltS1rem0_boxOk 10 ⟨1319, 1351, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_63 :
    ltS1rem0_boxOk 10 ⟨1351, 1383, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_64 :
    ltS1rem0_boxOk 10 ⟨1383, 1415, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_65 :
    ltS1rem0_boxOk 10 ⟨1415, 1447, 64, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_66 :
    ltS1rem0_boxOk 10 ⟨1447, 1511, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_67 :
    ltS1rem0_boxOk 10 ⟨1511, 1575, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_68 :
    ltS1rem0_boxOk 10 ⟨1575, 1639, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_69 :
    ltS1rem0_boxOk 10 ⟨1639, 1703, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_70 :
    ltS1rem0_boxOk 10 ⟨1703, 1767, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_71 :
    ltS1rem0_boxOk 10 ⟨1767, 1831, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_72 :
    ltS1rem0_boxOk 10 ⟨1831, 1895, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_73 :
    ltS1rem0_boxOk 10 ⟨1895, 1959, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_74 :
    ltS1rem0_boxOk 10 ⟨1959, 2023, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_75 :
    ltS1rem0_boxOk 10 ⟨2023, 2151, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_76 :
    ltS1rem0_boxOk 10 ⟨2151, 2279, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_77 :
    ltS1rem0_boxOk 10 ⟨2279, 2407, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_78 :
    ltS1rem0_boxOk 10 ⟨2407, 2535, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_79 :
    ltS1rem0_boxOk 10 ⟨2535, 2663, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_80 :
    ltS1rem0_boxOk 10 ⟨2663, 2791, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_81 :
    ltS1rem0_boxOk 10 ⟨2791, 2919, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_82 :
    ltS1rem0_boxOk 10 ⟨2919, 3047, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_83 :
    ltS1rem0_boxOk 10 ⟨3047, 3175, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_84 :
    ltS1rem0_boxOk 10 ⟨3175, 3431, 64, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_85 :
    ltS1rem0_boxOk 10 ⟨6862, 7271, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_86 :
    ltS1rem0_boxOk 10 ⟨7271, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem0_m11 ltS1rem0_m11Col ltS1rem0_hsI
      10 60 1
      1255 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem0_m11 ltS1rem0_m11Col ltS1rem0_hsI
      10 60 1
      11 1 (ltS1rem0_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_59 <|
  hr
private theorem ltS1rem0_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem0_m11 ltS1rem0_m11Col ltS1rem0_hsI
      10 60 1
      1255 64 ltS1rem0_sp10_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp10_86 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem0_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem0_m11 ltS1rem0_m11Col ltS1rem0_hsI
      10 60 1
      11 1 ltS1rem0_sp10_boxes = true :=
  ltS1rem0_sp10_ok_s0 <|
  ltS1rem0_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
