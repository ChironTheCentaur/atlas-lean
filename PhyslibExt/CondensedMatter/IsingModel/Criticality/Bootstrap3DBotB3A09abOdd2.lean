/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09abCore

/-!
# Mixed Odd Chunk 2 for `[0.517,0.5184]x[1.2555,1.257]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b3a_09ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_09ab_od2_0 :
    b3a_09ab_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_1 :
    b3a_09ab_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_2 :
    b3a_09ab_odBoxOk 2
      ⟨50, 51, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_3 :
    b3a_09ab_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_4 :
    b3a_09ab_odBoxOk 2
      ⟨103, 104, 32, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_5 :
    b3a_09ab_odBoxOk 2
      ⟨208, 209, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_6 :
    b3a_09ab_odBoxOk 2
      ⟨209, 210, 64, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_7 :
    b3a_09ab_odBoxOk 2
      ⟨420, 421, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_8 :
    b3a_09ab_odBoxOk 2
      ⟨421, 423, 128, 45, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_9 :
    b3a_09ab_odBoxOk 2
      ⟨423, 425, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_10 :
    b3a_09ab_odBoxOk 2
      ⟨425, 427, 128, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_11 :
    b3a_09ab_odBoxOk 2
      ⟨427, 431, 128, 45, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_12 :
    b3a_09ab_odBoxOk 2
      ⟨431, 435, 128, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_13 :
    b3a_09ab_odBoxOk 2
      ⟨435, 439, 128, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_14 :
    b3a_09ab_odBoxOk 2
      ⟨439, 447, 128, 45, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_15 :
    b3a_09ab_odBoxOk 2
      ⟨447, 455, 128, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_16 :
    b3a_09ab_odBoxOk 2
      ⟨455, 459, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_17 :
    b3a_09ab_odBoxOk 2
      ⟨459, 463, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_18 :
    b3a_09ab_odBoxOk 2
      ⟨463, 471, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_19 :
    b3a_09ab_odBoxOk 2
      ⟨471, 479, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_20 :
    b3a_09ab_odBoxOk 2
      ⟨479, 487, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_21 :
    b3a_09ab_odBoxOk 2
      ⟨487, 495, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_22 :
    b3a_09ab_odBoxOk 2
      ⟨495, 503, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_23 :
    b3a_09ab_odBoxOk 2
      ⟨503, 511, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_24 :
    b3a_09ab_odBoxOk 2
      ⟨511, 519, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_25 :
    b3a_09ab_odBoxOk 2
      ⟨519, 527, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_26 :
    b3a_09ab_odBoxOk 2
      ⟨527, 535, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_27 :
    b3a_09ab_odBoxOk 2
      ⟨535, 543, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_28 :
    b3a_09ab_odBoxOk 2
      ⟨543, 551, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_29 :
    b3a_09ab_odBoxOk 2
      ⟨551, 559, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_30 :
    b3a_09ab_odBoxOk 2
      ⟨559, 567, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_31 :
    b3a_09ab_odBoxOk 2
      ⟨567, 575, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_32 :
    b3a_09ab_odBoxOk 2
      ⟨575, 583, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_33 :
    b3a_09ab_odBoxOk 2
      ⟨583, 591, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_34 :
    b3a_09ab_odBoxOk 2
      ⟨591, 599, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_35 :
    b3a_09ab_odBoxOk 2
      ⟨599, 607, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_36 :
    b3a_09ab_odBoxOk 2
      ⟨607, 615, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_37 :
    b3a_09ab_odBoxOk 2
      ⟨615, 623, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_38 :
    b3a_09ab_odBoxOk 2
      ⟨623, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_39 :
    b3a_09ab_odBoxOk 2
      ⟨631, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_40 :
    b3a_09ab_odBoxOk 2
      ⟨639, 643, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_41 :
    b3a_09ab_odBoxOk 2
      ⟨643, 647, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_42 :
    b3a_09ab_odBoxOk 2
      ⟨647, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_43 :
    b3a_09ab_odBoxOk 2
      ⟨651, 655, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_44 :
    b3a_09ab_odBoxOk 2
      ⟨655, 659, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_45 :
    b3a_09ab_odBoxOk 2
      ⟨659, 663, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_46 :
    b3a_09ab_odBoxOk 2
      ⟨663, 667, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_47 :
    b3a_09ab_odBoxOk 2
      ⟨667, 671, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_48 :
    b3a_09ab_odBoxOk 2
      ⟨671, 675, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_49 :
    b3a_09ab_odBoxOk 2
      ⟨675, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_50 :
    b3a_09ab_odBoxOk 2
      ⟨679, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_51 :
    b3a_09ab_odBoxOk 2
      ⟨683, 691, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_52 :
    b3a_09ab_odBoxOk 2
      ⟨691, 699, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_53 :
    b3a_09ab_odBoxOk 2
      ⟨699, 707, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_54 :
    b3a_09ab_odBoxOk 2
      ⟨707, 715, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_55 :
    b3a_09ab_odBoxOk 2
      ⟨715, 723, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_56 :
    b3a_09ab_odBoxOk 2
      ⟨723, 731, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_57 :
    b3a_09ab_odBoxOk 2
      ⟨731, 747, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_58 :
    b3a_09ab_odBoxOk 2
      ⟨747, 763, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_59 :
    b3a_09ab_odBoxOk 2
      ⟨763, 779, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_60 :
    b3a_09ab_odBoxOk 2
      ⟨779, 795, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_61 :
    b3a_09ab_odBoxOk 2
      ⟨795, 811, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_62 :
    b3a_09ab_odBoxOk 2
      ⟨811, 827, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_63 :
    b3a_09ab_odBoxOk 2
      ⟨827, 843, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_64 :
    b3a_09ab_odBoxOk 2
      ⟨843, 859, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_65 :
    b3a_09ab_odBoxOk 2
      ⟨859, 891, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_66 :
    b3a_09ab_odBoxOk 2
      ⟨891, 923, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_67 :
    b3a_09ab_odBoxOk 2
      ⟨923, 955, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_68 :
    b3a_09ab_odBoxOk 2
      ⟨955, 987, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_69 :
    b3a_09ab_odBoxOk 2
      ⟨987, 1019, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_70 :
    b3a_09ab_odBoxOk 2
      ⟨1019, 1051, 128, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_71 :
    b3a_09ab_odBoxOk 2
      ⟨1051, 1083, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_72 :
    b3a_09ab_odBoxOk 2
      ⟨1083, 1115, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_73 :
    b3a_09ab_odBoxOk 2
      ⟨1115, 1147, 128, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_74 :
    b3a_09ab_odBoxOk 2
      ⟨1147, 1179, 128, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_75 :
    b3a_09ab_odBoxOk 2
      ⟨1179, 1211, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_76 :
    b3a_09ab_odBoxOk 2
      ⟨1211, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_77 :
    b3a_09ab_odBoxOk 2
      ⟨1275, 1339, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_78 :
    b3a_09ab_odBoxOk 2
      ⟨1339, 1403, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_79 :
    b3a_09ab_odBoxOk 2
      ⟨1403, 1467, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_80 :
    b3a_09ab_odBoxOk 2
      ⟨1467, 1531, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_81 :
    b3a_09ab_odBoxOk 2
      ⟨1531, 1595, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_82 :
    b3a_09ab_odBoxOk 2
      ⟨1595, 1659, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_83 :
    b3a_09ab_odBoxOk 2
      ⟨1659, 1723, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_84 :
    b3a_09ab_odBoxOk 2
      ⟨1723, 1787, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_85 :
    b3a_09ab_odBoxOk 2
      ⟨1787, 1851, 128, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_86 :
    b3a_09ab_odBoxOk 2
      ⟨1851, 1915, 128, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_87 :
    b3a_09ab_odBoxOk 2
      ⟨1915, 2043, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_88 :
    b3a_09ab_odBoxOk 2
      ⟨2043, 2171, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_89 :
    b3a_09ab_odBoxOk 2
      ⟨2171, 2299, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_90 :
    b3a_09ab_odBoxOk 2
      ⟨2299, 2427, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_91 :
    b3a_09ab_odBoxOk 2
      ⟨2427, 2555, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_92 :
    b3a_09ab_odBoxOk 2
      ⟨2555, 2683, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_93 :
    b3a_09ab_odBoxOk 2
      ⟨2683, 2811, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_94 :
    b3a_09ab_odBoxOk 2
      ⟨2811, 2939, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_95 :
    b3a_09ab_odBoxOk 2
      ⟨2939, 3067, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_96 :
    b3a_09ab_odBoxOk 2
      ⟨3067, 3323, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_97 :
    b3a_09ab_odBoxOk 2
      ⟨3323, 3579, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_98 :
    b3a_09ab_odBoxOk 2
      ⟨3579, 3835, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_99 :
    b3a_09ab_odBoxOk 2
      ⟨3835, 4091, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_100 :
    b3a_09ab_odBoxOk 2
      ⟨4091, 4347, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_101 :
    b3a_09ab_odBoxOk 2
      ⟨4347, 4603, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_102 :
    b3a_09ab_odBoxOk 2
      ⟨4603, 4859, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_103 :
    b3a_09ab_odBoxOk 2
      ⟨4859, 5115, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_104 :
    b3a_09ab_odBoxOk 2
      ⟨5115, 5371, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_105 :
    b3a_09ab_odBoxOk 2
      ⟨5371, 5883, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_106 :
    b3a_09ab_odBoxOk 2
      ⟨5883, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09ab_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09ab_pPos b3a_09ab_pNeg b3a_09ab_pPosCol b3a_09ab_pNegCol
      5170 5184 12555 12570 10000 2
      48 1
      779 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09ab_pPos b3a_09ab_pNeg b3a_09ab_pPosCol b3a_09ab_pNegCol
      5170 5184 12555 12570 10000 2
      48 1
      3 1 (b3a_09ab_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_59 <|
  hr
private theorem b3a_09ab_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09ab_pPos b3a_09ab_pNeg b3a_09ab_pPosCol b3a_09ab_pNegCol
      5170 5184 12555 12570 10000 2
      48 1
      779 128 b3a_09ab_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09ab_od2_106 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_09ab_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09ab_pPos b3a_09ab_pNeg b3a_09ab_pPosCol b3a_09ab_pNegCol
      5170 5184 12555 12570 10000 2
      48 1
      3 1 b3a_09ab_od2_boxes = true :=
  b3a_09ab_od2_ok_s0 <|
  b3a_09ab_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
