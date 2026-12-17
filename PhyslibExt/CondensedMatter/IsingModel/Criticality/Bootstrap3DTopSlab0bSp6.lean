/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bCore

/-!
# Single Spin Chunk 6 for `[0.51735, 0.51770] x [1.4250, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..14]` for `top_0b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_0b_sp14_0 :
    top_0b_boxOk 14 ⟨480, 481, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_1 :
    top_0b_boxOk 14 ⟨481, 482, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_2 :
    top_0b_boxOk 14 ⟨482, 483, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_3 :
    top_0b_boxOk 14 ⟨483, 484, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_4 :
    top_0b_boxOk 14 ⟨484, 485, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_5 :
    top_0b_boxOk 14 ⟨485, 486, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_6 :
    top_0b_boxOk 14 ⟨486, 487, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_7 :
    top_0b_boxOk 14 ⟨487, 488, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_8 :
    top_0b_boxOk 14 ⟨488, 489, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_9 :
    top_0b_boxOk 14 ⟨489, 491, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_10 :
    top_0b_boxOk 14 ⟨491, 493, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_11 :
    top_0b_boxOk 14 ⟨493, 495, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_12 :
    top_0b_boxOk 14 ⟨495, 497, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_13 :
    top_0b_boxOk 14 ⟨497, 499, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_14 :
    top_0b_boxOk 14 ⟨499, 501, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_15 :
    top_0b_boxOk 14 ⟨501, 503, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_16 :
    top_0b_boxOk 14 ⟨503, 505, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_17 :
    top_0b_boxOk 14 ⟨505, 507, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_18 :
    top_0b_boxOk 14 ⟨507, 509, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_19 :
    top_0b_boxOk 14 ⟨509, 511, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_20 :
    top_0b_boxOk 14 ⟨511, 513, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_21 :
    top_0b_boxOk 14 ⟨513, 515, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_22 :
    top_0b_boxOk 14 ⟨515, 517, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_23 :
    top_0b_boxOk 14 ⟨517, 519, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_24 :
    top_0b_boxOk 14 ⟨519, 521, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_25 :
    top_0b_boxOk 14 ⟨521, 523, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_26 :
    top_0b_boxOk 14 ⟨523, 525, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_27 :
    top_0b_boxOk 14 ⟨525, 527, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_28 :
    top_0b_boxOk 14 ⟨527, 529, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_29 :
    top_0b_boxOk 14 ⟨529, 531, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_30 :
    top_0b_boxOk 14 ⟨531, 533, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_31 :
    top_0b_boxOk 14 ⟨533, 535, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_32 :
    top_0b_boxOk 14 ⟨535, 539, 32, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_33 :
    top_0b_boxOk 14 ⟨539, 543, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_34 :
    top_0b_boxOk 14 ⟨543, 547, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_35 :
    top_0b_boxOk 14 ⟨547, 551, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_36 :
    top_0b_boxOk 14 ⟨551, 555, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_37 :
    top_0b_boxOk 14 ⟨555, 559, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_38 :
    top_0b_boxOk 14 ⟨559, 563, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_39 :
    top_0b_boxOk 14 ⟨563, 567, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_40 :
    top_0b_boxOk 14 ⟨567, 571, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_41 :
    top_0b_boxOk 14 ⟨571, 575, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_42 :
    top_0b_boxOk 14 ⟨575, 579, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_43 :
    top_0b_boxOk 14 ⟨579, 583, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_44 :
    top_0b_boxOk 14 ⟨583, 587, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_45 :
    top_0b_boxOk 14 ⟨587, 591, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_46 :
    top_0b_boxOk 14 ⟨591, 595, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_47 :
    top_0b_boxOk 14 ⟨595, 599, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_48 :
    top_0b_boxOk 14 ⟨599, 607, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_49 :
    top_0b_boxOk 14 ⟨607, 615, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_50 :
    top_0b_boxOk 14 ⟨615, 623, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_51 :
    top_0b_boxOk 14 ⟨623, 631, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_52 :
    top_0b_boxOk 14 ⟨631, 639, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_53 :
    top_0b_boxOk 14 ⟨639, 647, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_54 :
    top_0b_boxOk 14 ⟨647, 655, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_55 :
    top_0b_boxOk 14 ⟨655, 663, 32, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_56 :
    top_0b_boxOk 14 ⟨663, 671, 32, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_57 :
    top_0b_boxOk 14 ⟨671, 679, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_58 :
    top_0b_boxOk 14 ⟨679, 687, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_59 :
    top_0b_boxOk 14 ⟨687, 695, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_60 :
    top_0b_boxOk 14 ⟨695, 703, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_61 :
    top_0b_boxOk 14 ⟨703, 719, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_62 :
    top_0b_boxOk 14 ⟨719, 735, 32, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_63 :
    top_0b_boxOk 14 ⟨735, 751, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_64 :
    top_0b_boxOk 14 ⟨751, 767, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_65 :
    top_0b_boxOk 14 ⟨767, 783, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_66 :
    top_0b_boxOk 14 ⟨783, 799, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_67 :
    top_0b_boxOk 14 ⟨799, 815, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_68 :
    top_0b_boxOk 14 ⟨815, 831, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_69 :
    top_0b_boxOk 14 ⟨831, 847, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_70 :
    top_0b_boxOk 14 ⟨847, 863, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_71 :
    top_0b_boxOk 14 ⟨863, 879, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_72 :
    top_0b_boxOk 14 ⟨879, 895, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_73 :
    top_0b_boxOk 14 ⟨895, 927, 32, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_74 :
    top_0b_boxOk 14 ⟨927, 959, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_75 :
    top_0b_boxOk 14 ⟨959, 991, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_76 :
    top_0b_boxOk 14 ⟨991, 1023, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_77 :
    top_0b_boxOk 14 ⟨1023, 1055, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_78 :
    top_0b_boxOk 14 ⟨1055, 1087, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_79 :
    top_0b_boxOk 14 ⟨1087, 1119, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_80 :
    top_0b_boxOk 14 ⟨1119, 1151, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_81 :
    top_0b_boxOk 14 ⟨1151, 1183, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_82 :
    top_0b_boxOk 14 ⟨1183, 1215, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_83 :
    top_0b_boxOk 14 ⟨1215, 1247, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_84 :
    top_0b_boxOk 14 ⟨1247, 1279, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_85 :
    top_0b_boxOk 14 ⟨1279, 1343, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_86 :
    top_0b_boxOk 14 ⟨1343, 1407, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_87 :
    top_0b_boxOk 14 ⟨1407, 1471, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_88 :
    top_0b_boxOk 14 ⟨1471, 1535, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_89 :
    top_0b_boxOk 14 ⟨1535, 1599, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_90 :
    top_0b_boxOk 14 ⟨1599, 1663, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_91 :
    top_0b_boxOk 14 ⟨1663, 1727, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_92 :
    top_0b_boxOk 14 ⟨1727, 1791, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_93 :
    top_0b_boxOk 14 ⟨1791, 1855, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_94 :
    top_0b_boxOk 14 ⟨1855, 1920, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp14_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      14 60 1
      695 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      14 60 1
      15 1 (top_0b_sp14_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_59 <|
  hr
private theorem top_0b_sp14_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      14 60 1
      695 32 top_0b_sp14_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp14_94 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_0b_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      14 60 1
      15 1 top_0b_sp14_boxes = true :=
  top_0b_sp14_ok_s0 <|
  top_0b_sp14_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
