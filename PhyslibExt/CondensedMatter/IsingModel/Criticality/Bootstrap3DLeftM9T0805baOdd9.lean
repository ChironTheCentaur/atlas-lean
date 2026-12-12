/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805baCore

/-!
# Mixed Odd Chunk 9 for `[0.5165,0.51675]x[1.3985,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t08_05ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_05ba_od9_0 :
    m9t08_05ba_odBoxOk 9
      ⟨160, 161, 16, 50, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_1 :
    m9t08_05ba_odBoxOk 9
      ⟨161, 163, 16, 50, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_2 :
    m9t08_05ba_odBoxOk 9
      ⟨163, 165, 16, 50, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_3 :
    m9t08_05ba_odBoxOk 9
      ⟨165, 166, 16, 50, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_4 :
    m9t08_05ba_odBoxOk 9
      ⟨166, 167, 16, 50, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_5 :
    m9t08_05ba_odBoxOk 9
      ⟨167, 168, 16, 50, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_6 :
    m9t08_05ba_odBoxOk 9
      ⟨168, 169, 16, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_7 :
    m9t08_05ba_odBoxOk 9
      ⟨338, 339, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_8 :
    m9t08_05ba_odBoxOk 9
      ⟨339, 340, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_9 :
    m9t08_05ba_odBoxOk 9
      ⟨340, 341, 32, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_10 :
    m9t08_05ba_odBoxOk 9
      ⟨341, 342, 32, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_11 :
    m9t08_05ba_odBoxOk 9
      ⟨684, 685, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_12 :
    m9t08_05ba_odBoxOk 9
      ⟨685, 686, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_13 :
    m9t08_05ba_odBoxOk 9
      ⟨686, 687, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_14 :
    m9t08_05ba_odBoxOk 9
      ⟨687, 688, 64, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_15 :
    m9t08_05ba_odBoxOk 9
      ⟨344, 345, 32, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_16 :
    m9t08_05ba_odBoxOk 9
      ⟨345, 346, 32, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_17 :
    m9t08_05ba_odBoxOk 9
      ⟨346, 347, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_18 :
    m9t08_05ba_odBoxOk 9
      ⟨347, 349, 32, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_19 :
    m9t08_05ba_odBoxOk 9
      ⟨349, 351, 32, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_20 :
    m9t08_05ba_odBoxOk 9
      ⟨351, 353, 32, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_21 :
    m9t08_05ba_odBoxOk 9
      ⟨353, 355, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_22 :
    m9t08_05ba_odBoxOk 9
      ⟨355, 359, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_23 :
    m9t08_05ba_odBoxOk 9
      ⟨359, 363, 32, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_24 :
    m9t08_05ba_odBoxOk 9
      ⟨363, 367, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_25 :
    m9t08_05ba_odBoxOk 9
      ⟨367, 371, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_26 :
    m9t08_05ba_odBoxOk 9
      ⟨371, 375, 32, 49, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_27 :
    m9t08_05ba_odBoxOk 9
      ⟨375, 383, 32, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_28 :
    m9t08_05ba_odBoxOk 9
      ⟨383, 391, 32, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_29 :
    m9t08_05ba_odBoxOk 9
      ⟨391, 399, 32, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_30 :
    m9t08_05ba_odBoxOk 9
      ⟨399, 407, 32, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_31 :
    m9t08_05ba_odBoxOk 9
      ⟨407, 415, 32, 48, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_32 :
    m9t08_05ba_odBoxOk 9
      ⟨415, 423, 32, 48, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_33 :
    m9t08_05ba_odBoxOk 9
      ⟨423, 431, 32, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_34 :
    m9t08_05ba_odBoxOk 9
      ⟨431, 439, 32, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_35 :
    m9t08_05ba_odBoxOk 9
      ⟨439, 447, 32, 47, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_36 :
    m9t08_05ba_odBoxOk 9
      ⟨447, 463, 32, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_37 :
    m9t08_05ba_odBoxOk 9
      ⟨463, 479, 32, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_38 :
    m9t08_05ba_odBoxOk 9
      ⟨479, 495, 32, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_39 :
    m9t08_05ba_odBoxOk 9
      ⟨495, 511, 32, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_40 :
    m9t08_05ba_odBoxOk 9
      ⟨511, 527, 32, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_41 :
    m9t08_05ba_odBoxOk 9
      ⟨527, 543, 32, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_42 :
    m9t08_05ba_odBoxOk 9
      ⟨543, 559, 32, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_43 :
    m9t08_05ba_odBoxOk 9
      ⟨559, 575, 32, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_44 :
    m9t08_05ba_odBoxOk 9
      ⟨575, 591, 32, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_45 :
    m9t08_05ba_odBoxOk 9
      ⟨591, 607, 32, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_46 :
    m9t08_05ba_odBoxOk 9
      ⟨607, 623, 32, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_47 :
    m9t08_05ba_odBoxOk 9
      ⟨623, 639, 32, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_48 :
    m9t08_05ba_odBoxOk 9
      ⟨639, 655, 32, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_49 :
    m9t08_05ba_odBoxOk 9
      ⟨655, 671, 32, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_50 :
    m9t08_05ba_odBoxOk 9
      ⟨671, 687, 32, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_51 :
    m9t08_05ba_odBoxOk 9
      ⟨687, 703, 32, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_52 :
    m9t08_05ba_odBoxOk 9
      ⟨703, 719, 32, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_53 :
    m9t08_05ba_odBoxOk 9
      ⟨719, 735, 32, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_54 :
    m9t08_05ba_odBoxOk 9
      ⟨735, 751, 32, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_55 :
    m9t08_05ba_odBoxOk 9
      ⟨751, 783, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_56 :
    m9t08_05ba_odBoxOk 9
      ⟨783, 815, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_57 :
    m9t08_05ba_odBoxOk 9
      ⟨815, 847, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_58 :
    m9t08_05ba_odBoxOk 9
      ⟨847, 879, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_59 :
    m9t08_05ba_odBoxOk 9
      ⟨879, 911, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_60 :
    m9t08_05ba_odBoxOk 9
      ⟨911, 943, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_61 :
    m9t08_05ba_odBoxOk 9
      ⟨943, 975, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_62 :
    m9t08_05ba_odBoxOk 9
      ⟨975, 1007, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_63 :
    m9t08_05ba_odBoxOk 9
      ⟨1007, 1039, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_64 :
    m9t08_05ba_odBoxOk 9
      ⟨1039, 1071, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_65 :
    m9t08_05ba_odBoxOk 9
      ⟨1071, 1103, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_66 :
    m9t08_05ba_odBoxOk 9
      ⟨1103, 1135, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_67 :
    m9t08_05ba_odBoxOk 9
      ⟨1135, 1167, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_68 :
    m9t08_05ba_odBoxOk 9
      ⟨1167, 1199, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_69 :
    m9t08_05ba_odBoxOk 9
      ⟨1199, 1231, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_70 :
    m9t08_05ba_odBoxOk 9
      ⟨1231, 1295, 32, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_71 :
    m9t08_05ba_odBoxOk 9
      ⟨1295, 1359, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_72 :
    m9t08_05ba_odBoxOk 9
      ⟨1359, 1423, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_73 :
    m9t08_05ba_odBoxOk 9
      ⟨1423, 1487, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_74 :
    m9t08_05ba_odBoxOk 9
      ⟨1487, 1551, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_75 :
    m9t08_05ba_odBoxOk 9
      ⟨1551, 1615, 32, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_76 :
    m9t08_05ba_odBoxOk 9
      ⟨1615, 1679, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_77 :
    m9t08_05ba_odBoxOk 9
      ⟨1679, 1743, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_78 :
    m9t08_05ba_odBoxOk 9
      ⟨1743, 1807, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_79 :
    m9t08_05ba_odBoxOk 9
      ⟨3614, 3727, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_80 :
    m9t08_05ba_odBoxOk 9
      ⟨3727, 3840, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_05ba_od9_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05ba_pPos m9t08_05ba_pNeg m9t08_05ba_pPosCol m9t08_05ba_pNegCol
      2066 2067 5594 5596 4000 9
      60 1
      911 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05ba_pPos m9t08_05ba_pNeg m9t08_05ba_pPosCol m9t08_05ba_pNegCol
      2066 2067 5594 5596 4000 9
      60 1
      10 1 (m9t08_05ba_od9_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_59 <|
  hr
private theorem m9t08_05ba_od9_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05ba_pPos m9t08_05ba_pNeg m9t08_05ba_pPosCol m9t08_05ba_pNegCol
      2066 2067 5594 5596 4000 9
      60 1
      911 32 m9t08_05ba_od9_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_05ba_od9_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_05ba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05ba_pPos m9t08_05ba_pNeg m9t08_05ba_pPosCol m9t08_05ba_pNegCol
      2066 2067 5594 5596 4000 9
      60 1
      10 1 m9t08_05ba_od9_boxes = true :=
  m9t08_05ba_od9_ok_s0 <|
  m9t08_05ba_od9_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
