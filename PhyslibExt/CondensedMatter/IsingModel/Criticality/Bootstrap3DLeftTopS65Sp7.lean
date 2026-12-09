/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS65Core

/-!
# Single Spin Chunk 7 for `[0.51650, 0.51680] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [16..18]` for `ltS65` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS65_sp16_0 :
    ltS65_boxOk 16 ⟨544, 545, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_1 :
    ltS65_boxOk 16 ⟨545, 546, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_2 :
    ltS65_boxOk 16 ⟨546, 547, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_3 :
    ltS65_boxOk 16 ⟨547, 548, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_4 :
    ltS65_boxOk 16 ⟨548, 549, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_5 :
    ltS65_boxOk 16 ⟨549, 551, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_6 :
    ltS65_boxOk 16 ⟨551, 553, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_7 :
    ltS65_boxOk 16 ⟨553, 555, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_8 :
    ltS65_boxOk 16 ⟨555, 557, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_9 :
    ltS65_boxOk 16 ⟨557, 559, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_10 :
    ltS65_boxOk 16 ⟨559, 561, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_11 :
    ltS65_boxOk 16 ⟨561, 563, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_12 :
    ltS65_boxOk 16 ⟨563, 565, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_13 :
    ltS65_boxOk 16 ⟨565, 567, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_14 :
    ltS65_boxOk 16 ⟨567, 569, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_15 :
    ltS65_boxOk 16 ⟨569, 571, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_16 :
    ltS65_boxOk 16 ⟨571, 573, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_17 :
    ltS65_boxOk 16 ⟨573, 575, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_18 :
    ltS65_boxOk 16 ⟨575, 577, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_19 :
    ltS65_boxOk 16 ⟨577, 579, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_20 :
    ltS65_boxOk 16 ⟨579, 581, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_21 :
    ltS65_boxOk 16 ⟨581, 583, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_22 :
    ltS65_boxOk 16 ⟨583, 587, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_23 :
    ltS65_boxOk 16 ⟨587, 591, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_24 :
    ltS65_boxOk 16 ⟨591, 595, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_25 :
    ltS65_boxOk 16 ⟨595, 599, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_26 :
    ltS65_boxOk 16 ⟨599, 603, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_27 :
    ltS65_boxOk 16 ⟨603, 607, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_28 :
    ltS65_boxOk 16 ⟨607, 611, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_29 :
    ltS65_boxOk 16 ⟨611, 615, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_30 :
    ltS65_boxOk 16 ⟨615, 619, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_31 :
    ltS65_boxOk 16 ⟨619, 623, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_32 :
    ltS65_boxOk 16 ⟨623, 627, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_33 :
    ltS65_boxOk 16 ⟨627, 631, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_34 :
    ltS65_boxOk 16 ⟨631, 635, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_35 :
    ltS65_boxOk 16 ⟨635, 639, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_36 :
    ltS65_boxOk 16 ⟨639, 643, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_37 :
    ltS65_boxOk 16 ⟨643, 647, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_38 :
    ltS65_boxOk 16 ⟨647, 655, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_39 :
    ltS65_boxOk 16 ⟨655, 663, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_40 :
    ltS65_boxOk 16 ⟨663, 671, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_41 :
    ltS65_boxOk 16 ⟨671, 679, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_42 :
    ltS65_boxOk 16 ⟨679, 687, 32, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_43 :
    ltS65_boxOk 16 ⟨687, 695, 32, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_44 :
    ltS65_boxOk 16 ⟨695, 703, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_45 :
    ltS65_boxOk 16 ⟨703, 711, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_46 :
    ltS65_boxOk 16 ⟨711, 719, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_47 :
    ltS65_boxOk 16 ⟨719, 727, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_48 :
    ltS65_boxOk 16 ⟨727, 735, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_49 :
    ltS65_boxOk 16 ⟨735, 743, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_50 :
    ltS65_boxOk 16 ⟨743, 751, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_51 :
    ltS65_boxOk 16 ⟨751, 759, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_52 :
    ltS65_boxOk 16 ⟨759, 775, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_53 :
    ltS65_boxOk 16 ⟨775, 791, 32, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_54 :
    ltS65_boxOk 16 ⟨791, 807, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_55 :
    ltS65_boxOk 16 ⟨807, 823, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_56 :
    ltS65_boxOk 16 ⟨823, 839, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_57 :
    ltS65_boxOk 16 ⟨839, 855, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_58 :
    ltS65_boxOk 16 ⟨855, 871, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_59 :
    ltS65_boxOk 16 ⟨871, 887, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_60 :
    ltS65_boxOk 16 ⟨887, 903, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_61 :
    ltS65_boxOk 16 ⟨903, 919, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_62 :
    ltS65_boxOk 16 ⟨919, 935, 32, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_63 :
    ltS65_boxOk 16 ⟨935, 951, 32, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_64 :
    ltS65_boxOk 16 ⟨951, 967, 32, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_65 :
    ltS65_boxOk 16 ⟨967, 999, 32, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_66 :
    ltS65_boxOk 16 ⟨999, 1031, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_67 :
    ltS65_boxOk 16 ⟨1031, 1063, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_68 :
    ltS65_boxOk 16 ⟨1063, 1095, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_69 :
    ltS65_boxOk 16 ⟨1095, 1127, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_70 :
    ltS65_boxOk 16 ⟨1127, 1159, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_71 :
    ltS65_boxOk 16 ⟨1159, 1191, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_72 :
    ltS65_boxOk 16 ⟨1191, 1223, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_73 :
    ltS65_boxOk 16 ⟨1223, 1255, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_74 :
    ltS65_boxOk 16 ⟨1255, 1287, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_75 :
    ltS65_boxOk 16 ⟨1287, 1319, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_76 :
    ltS65_boxOk 16 ⟨1319, 1351, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_77 :
    ltS65_boxOk 16 ⟨1351, 1383, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_78 :
    ltS65_boxOk 16 ⟨1383, 1447, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_79 :
    ltS65_boxOk 16 ⟨1447, 1511, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_80 :
    ltS65_boxOk 16 ⟨1511, 1575, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_81 :
    ltS65_boxOk 16 ⟨1575, 1639, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_82 :
    ltS65_boxOk 16 ⟨1639, 1703, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_83 :
    ltS65_boxOk 16 ⟨1703, 1767, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_84 :
    ltS65_boxOk 16 ⟨1767, 1831, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_85 :
    ltS65_boxOk 16 ⟨1831, 1920, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp16_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      16 60 1
      887 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      16 60 1
      17 1 (ltS65_sp16_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_59 <|
  hr
private theorem ltS65_sp16_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      16 60 1
      887 32 ltS65_sp16_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp16_85 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS65_sp16_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      16 60 1
      17 1 ltS65_sp16_boxes = true :=
  ltS65_sp16_ok_s0 <|
  ltS65_sp16_ok_last

private theorem ltS65_sp18_0 :
    ltS65_boxOk 18 ⟨304, 305, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_1 :
    ltS65_boxOk 18 ⟨305, 306, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_2 :
    ltS65_boxOk 18 ⟨306, 307, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_3 :
    ltS65_boxOk 18 ⟨307, 308, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_4 :
    ltS65_boxOk 18 ⟨308, 309, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_5 :
    ltS65_boxOk 18 ⟨309, 310, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_6 :
    ltS65_boxOk 18 ⟨310, 311, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_7 :
    ltS65_boxOk 18 ⟨311, 312, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_8 :
    ltS65_boxOk 18 ⟨312, 313, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_9 :
    ltS65_boxOk 18 ⟨313, 314, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_10 :
    ltS65_boxOk 18 ⟨314, 315, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_11 :
    ltS65_boxOk 18 ⟨315, 316, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_12 :
    ltS65_boxOk 18 ⟨158, 159, 8, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_13 :
    ltS65_boxOk 18 ⟨159, 160, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_14 :
    ltS65_boxOk 18 ⟨160, 161, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_15 :
    ltS65_boxOk 18 ⟨161, 162, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_16 :
    ltS65_boxOk 18 ⟨162, 163, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_17 :
    ltS65_boxOk 18 ⟨163, 164, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_18 :
    ltS65_boxOk 18 ⟨164, 165, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_19 :
    ltS65_boxOk 18 ⟨165, 166, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_20 :
    ltS65_boxOk 18 ⟨166, 167, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_21 :
    ltS65_boxOk 18 ⟨167, 168, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_22 :
    ltS65_boxOk 18 ⟨168, 169, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_23 :
    ltS65_boxOk 18 ⟨169, 170, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_24 :
    ltS65_boxOk 18 ⟨170, 171, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_25 :
    ltS65_boxOk 18 ⟨171, 172, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_26 :
    ltS65_boxOk 18 ⟨172, 173, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_27 :
    ltS65_boxOk 18 ⟨173, 174, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_28 :
    ltS65_boxOk 18 ⟨87, 88, 4, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_29 :
    ltS65_boxOk 18 ⟨88, 89, 4, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_30 :
    ltS65_boxOk 18 ⟨89, 90, 4, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_31 :
    ltS65_boxOk 18 ⟨90, 91, 4, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_32 :
    ltS65_boxOk 18 ⟨91, 92, 4, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_33 :
    ltS65_boxOk 18 ⟨92, 93, 4, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_34 :
    ltS65_boxOk 18 ⟨93, 94, 4, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_35 :
    ltS65_boxOk 18 ⟨94, 95, 4, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_36 :
    ltS65_boxOk 18 ⟨95, 96, 4, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_37 :
    ltS65_boxOk 18 ⟨96, 97, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_38 :
    ltS65_boxOk 18 ⟨97, 98, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_39 :
    ltS65_boxOk 18 ⟨98, 99, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_40 :
    ltS65_boxOk 18 ⟨99, 100, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_41 :
    ltS65_boxOk 18 ⟨100, 101, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_42 :
    ltS65_boxOk 18 ⟨101, 103, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_43 :
    ltS65_boxOk 18 ⟨103, 105, 4, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_44 :
    ltS65_boxOk 18 ⟨105, 107, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_45 :
    ltS65_boxOk 18 ⟨107, 109, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_46 :
    ltS65_boxOk 18 ⟨109, 111, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_47 :
    ltS65_boxOk 18 ⟨111, 113, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_48 :
    ltS65_boxOk 18 ⟨113, 115, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_49 :
    ltS65_boxOk 18 ⟨115, 117, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_50 :
    ltS65_boxOk 18 ⟨117, 119, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_51 :
    ltS65_boxOk 18 ⟨119, 121, 4, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_52 :
    ltS65_boxOk 18 ⟨121, 123, 4, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_53 :
    ltS65_boxOk 18 ⟨123, 125, 4, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_54 :
    ltS65_boxOk 18 ⟨125, 127, 4, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_55 :
    ltS65_boxOk 18 ⟨127, 131, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_56 :
    ltS65_boxOk 18 ⟨131, 135, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_57 :
    ltS65_boxOk 18 ⟨135, 139, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_58 :
    ltS65_boxOk 18 ⟨139, 143, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_59 :
    ltS65_boxOk 18 ⟨143, 147, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_60 :
    ltS65_boxOk 18 ⟨147, 151, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_61 :
    ltS65_boxOk 18 ⟨151, 155, 4, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_62 :
    ltS65_boxOk 18 ⟨155, 159, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_63 :
    ltS65_boxOk 18 ⟨159, 163, 4, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_64 :
    ltS65_boxOk 18 ⟨163, 167, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_65 :
    ltS65_boxOk 18 ⟨167, 171, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_66 :
    ltS65_boxOk 18 ⟨171, 175, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_67 :
    ltS65_boxOk 18 ⟨175, 183, 4, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_68 :
    ltS65_boxOk 18 ⟨183, 191, 4, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_69 :
    ltS65_boxOk 18 ⟨191, 199, 4, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_70 :
    ltS65_boxOk 18 ⟨199, 207, 4, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_71 :
    ltS65_boxOk 18 ⟨207, 215, 4, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_72 :
    ltS65_boxOk 18 ⟨215, 223, 4, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_73 :
    ltS65_boxOk 18 ⟨223, 231, 4, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS65_sp18_74 :
    ltS65_boxOk 18 ⟨231, 240, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS65_sp18_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS65_m11 ltS65_m11Col ltS65_hsI
      18 60 1 19 1 ltS65_sp18_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS65_sp18_74 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
