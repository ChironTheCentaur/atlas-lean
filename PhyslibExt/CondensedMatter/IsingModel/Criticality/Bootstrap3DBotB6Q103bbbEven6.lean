/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbCore

/-!
# Mixed Even Chunk 6 for `[0.518225,0.5184]x[1.39625,1.3965]` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `b6q1_03bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03bbb_ev12_0 :
    b6q1_03bbb_evBoxOk 12 ⟨416, 417, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_1 :
    b6q1_03bbb_evBoxOk 12 ⟨417, 419, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_2 :
    b6q1_03bbb_evBoxOk 12 ⟨419, 421, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_3 :
    b6q1_03bbb_evBoxOk 12 ⟨421, 423, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_4 :
    b6q1_03bbb_evBoxOk 12 ⟨423, 425, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_5 :
    b6q1_03bbb_evBoxOk 12 ⟨425, 427, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_6 :
    b6q1_03bbb_evBoxOk 12 ⟨427, 431, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_7 :
    b6q1_03bbb_evBoxOk 12 ⟨431, 435, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_8 :
    b6q1_03bbb_evBoxOk 12 ⟨435, 439, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_9 :
    b6q1_03bbb_evBoxOk 12 ⟨439, 443, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_10 :
    b6q1_03bbb_evBoxOk 12 ⟨443, 447, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_11 :
    b6q1_03bbb_evBoxOk 12 ⟨447, 451, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_12 :
    b6q1_03bbb_evBoxOk 12 ⟨451, 455, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_13 :
    b6q1_03bbb_evBoxOk 12 ⟨455, 459, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_14 :
    b6q1_03bbb_evBoxOk 12 ⟨459, 463, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_15 :
    b6q1_03bbb_evBoxOk 12 ⟨463, 467, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_16 :
    b6q1_03bbb_evBoxOk 12 ⟨467, 471, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_17 :
    b6q1_03bbb_evBoxOk 12 ⟨471, 475, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_18 :
    b6q1_03bbb_evBoxOk 12 ⟨475, 479, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_19 :
    b6q1_03bbb_evBoxOk 12 ⟨479, 487, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_20 :
    b6q1_03bbb_evBoxOk 12 ⟨487, 495, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_21 :
    b6q1_03bbb_evBoxOk 12 ⟨495, 503, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_22 :
    b6q1_03bbb_evBoxOk 12 ⟨503, 511, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_23 :
    b6q1_03bbb_evBoxOk 12 ⟨511, 519, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_24 :
    b6q1_03bbb_evBoxOk 12 ⟨519, 527, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_25 :
    b6q1_03bbb_evBoxOk 12 ⟨527, 535, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_26 :
    b6q1_03bbb_evBoxOk 12 ⟨535, 543, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_27 :
    b6q1_03bbb_evBoxOk 12 ⟨543, 551, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_28 :
    b6q1_03bbb_evBoxOk 12 ⟨551, 559, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_29 :
    b6q1_03bbb_evBoxOk 12 ⟨559, 567, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_30 :
    b6q1_03bbb_evBoxOk 12 ⟨567, 575, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_31 :
    b6q1_03bbb_evBoxOk 12 ⟨575, 583, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_32 :
    b6q1_03bbb_evBoxOk 12 ⟨583, 591, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_33 :
    b6q1_03bbb_evBoxOk 12 ⟨591, 599, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_34 :
    b6q1_03bbb_evBoxOk 12 ⟨599, 607, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_35 :
    b6q1_03bbb_evBoxOk 12 ⟨607, 615, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_36 :
    b6q1_03bbb_evBoxOk 12 ⟨615, 623, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_37 :
    b6q1_03bbb_evBoxOk 12 ⟨623, 631, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_38 :
    b6q1_03bbb_evBoxOk 12 ⟨631, 639, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_39 :
    b6q1_03bbb_evBoxOk 12 ⟨639, 647, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_40 :
    b6q1_03bbb_evBoxOk 12 ⟨647, 655, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_41 :
    b6q1_03bbb_evBoxOk 12 ⟨655, 663, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_42 :
    b6q1_03bbb_evBoxOk 12 ⟨663, 671, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_43 :
    b6q1_03bbb_evBoxOk 12 ⟨671, 679, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_44 :
    b6q1_03bbb_evBoxOk 12 ⟨679, 687, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_45 :
    b6q1_03bbb_evBoxOk 12 ⟨687, 695, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_46 :
    b6q1_03bbb_evBoxOk 12 ⟨695, 703, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_47 :
    b6q1_03bbb_evBoxOk 12 ⟨703, 711, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_48 :
    b6q1_03bbb_evBoxOk 12 ⟨711, 719, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_49 :
    b6q1_03bbb_evBoxOk 12 ⟨719, 727, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_50 :
    b6q1_03bbb_evBoxOk 12 ⟨727, 735, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_51 :
    b6q1_03bbb_evBoxOk 12 ⟨735, 743, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_52 :
    b6q1_03bbb_evBoxOk 12 ⟨743, 751, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_53 :
    b6q1_03bbb_evBoxOk 12 ⟨751, 759, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_54 :
    b6q1_03bbb_evBoxOk 12 ⟨759, 767, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_55 :
    b6q1_03bbb_evBoxOk 12 ⟨767, 775, 32, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_56 :
    b6q1_03bbb_evBoxOk 12 ⟨775, 783, 32, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_57 :
    b6q1_03bbb_evBoxOk 12 ⟨783, 791, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_58 :
    b6q1_03bbb_evBoxOk 12 ⟨791, 799, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_59 :
    b6q1_03bbb_evBoxOk 12 ⟨799, 815, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_60 :
    b6q1_03bbb_evBoxOk 12 ⟨815, 831, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_61 :
    b6q1_03bbb_evBoxOk 12 ⟨831, 847, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_62 :
    b6q1_03bbb_evBoxOk 12 ⟨847, 863, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_63 :
    b6q1_03bbb_evBoxOk 12 ⟨863, 879, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_64 :
    b6q1_03bbb_evBoxOk 12 ⟨879, 895, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_65 :
    b6q1_03bbb_evBoxOk 12 ⟨895, 911, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_66 :
    b6q1_03bbb_evBoxOk 12 ⟨911, 927, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_67 :
    b6q1_03bbb_evBoxOk 12 ⟨927, 943, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_68 :
    b6q1_03bbb_evBoxOk 12 ⟨943, 959, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_69 :
    b6q1_03bbb_evBoxOk 12 ⟨959, 975, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_70 :
    b6q1_03bbb_evBoxOk 12 ⟨975, 991, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_71 :
    b6q1_03bbb_evBoxOk 12 ⟨991, 1007, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_72 :
    b6q1_03bbb_evBoxOk 12 ⟨1007, 1023, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_73 :
    b6q1_03bbb_evBoxOk 12 ⟨1023, 1039, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_74 :
    b6q1_03bbb_evBoxOk 12 ⟨1039, 1055, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_75 :
    b6q1_03bbb_evBoxOk 12 ⟨1055, 1071, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_76 :
    b6q1_03bbb_evBoxOk 12 ⟨1071, 1087, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_77 :
    b6q1_03bbb_evBoxOk 12 ⟨1087, 1119, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_78 :
    b6q1_03bbb_evBoxOk 12 ⟨1119, 1151, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_79 :
    b6q1_03bbb_evBoxOk 12 ⟨1151, 1183, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_80 :
    b6q1_03bbb_evBoxOk 12 ⟨1183, 1215, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_81 :
    b6q1_03bbb_evBoxOk 12 ⟨1215, 1247, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_82 :
    b6q1_03bbb_evBoxOk 12 ⟨1247, 1279, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_83 :
    b6q1_03bbb_evBoxOk 12 ⟨1279, 1311, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_84 :
    b6q1_03bbb_evBoxOk 12 ⟨1311, 1343, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_85 :
    b6q1_03bbb_evBoxOk 12 ⟨1343, 1375, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_86 :
    b6q1_03bbb_evBoxOk 12 ⟨1375, 1407, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_87 :
    b6q1_03bbb_evBoxOk 12 ⟨1407, 1439, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_88 :
    b6q1_03bbb_evBoxOk 12 ⟨1439, 1471, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_89 :
    b6q1_03bbb_evBoxOk 12 ⟨1471, 1503, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_90 :
    b6q1_03bbb_evBoxOk 12 ⟨1503, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_ev12_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_m11 b6q1_03bbb_m12 b6q1_03bbb_m22
      b6q1_03bbb_m11Col b6q1_03bbb_m12Col b6q1_03bbb_m22Col
      b6q1_03bbb_hsI b6q1_03bbb_hσI b6q1_03bbb_heI
      12 48 1
      815 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_m11 b6q1_03bbb_m12 b6q1_03bbb_m22
      b6q1_03bbb_m11Col b6q1_03bbb_m12Col b6q1_03bbb_m22Col
      b6q1_03bbb_hsI b6q1_03bbb_hσI b6q1_03bbb_heI
      12 48 1
      13 1 (b6q1_03bbb_ev12_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_59 <|
  hr
private theorem b6q1_03bbb_ev12_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_m11 b6q1_03bbb_m12 b6q1_03bbb_m22
      b6q1_03bbb_m11Col b6q1_03bbb_m12Col b6q1_03bbb_m22Col
      b6q1_03bbb_hsI b6q1_03bbb_hσI b6q1_03bbb_heI
      12 48 1
      815 32 b6q1_03bbb_ev12_boxes_c1 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_ev12_90 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6q1_03bbb_ev12_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_m11 b6q1_03bbb_m12 b6q1_03bbb_m22
      b6q1_03bbb_m11Col b6q1_03bbb_m12Col b6q1_03bbb_m22Col
      b6q1_03bbb_hsI b6q1_03bbb_hσI b6q1_03bbb_heI
      12 48 1
      13 1 b6q1_03bbb_ev12_boxes = true :=
  b6q1_03bbb_ev12_ok_s0 <|
  b6q1_03bbb_ev12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
