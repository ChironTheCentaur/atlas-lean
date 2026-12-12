/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B03aaCore

/-!
# Mixed Odd Chunk 2 for `[0.517,0.5184]x[1.278,1.2795]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b3b_03aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_03aa_od2_0 :
    b3b_03aa_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_1 :
    b3b_03aa_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_2 :
    b3b_03aa_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_3 :
    b3b_03aa_odBoxOk 2
      ⟨51, 52, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_4 :
    b3b_03aa_odBoxOk 2
      ⟨104, 105, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_5 :
    b3b_03aa_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_6 :
    b3b_03aa_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_7 :
    b3b_03aa_odBoxOk 2
      ⟨107, 108, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_8 :
    b3b_03aa_odBoxOk 2
      ⟨108, 109, 32, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_9 :
    b3b_03aa_odBoxOk 2
      ⟨218, 219, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_10 :
    b3b_03aa_odBoxOk 2
      ⟨219, 220, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_11 :
    b3b_03aa_odBoxOk 2
      ⟨220, 221, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_12 :
    b3b_03aa_odBoxOk 2
      ⟨221, 222, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_13 :
    b3b_03aa_odBoxOk 2
      ⟨222, 223, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_14 :
    b3b_03aa_odBoxOk 2
      ⟨223, 224, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_15 :
    b3b_03aa_odBoxOk 2
      ⟨448, 449, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_16 :
    b3b_03aa_odBoxOk 2
      ⟨449, 450, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_17 :
    b3b_03aa_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_18 :
    b3b_03aa_odBoxOk 2
      ⟨451, 453, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_19 :
    b3b_03aa_odBoxOk 2
      ⟨453, 455, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_20 :
    b3b_03aa_odBoxOk 2
      ⟨455, 457, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_21 :
    b3b_03aa_odBoxOk 2
      ⟨457, 459, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_22 :
    b3b_03aa_odBoxOk 2
      ⟨459, 461, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_23 :
    b3b_03aa_odBoxOk 2
      ⟨461, 463, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_24 :
    b3b_03aa_odBoxOk 2
      ⟨463, 465, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_25 :
    b3b_03aa_odBoxOk 2
      ⟨465, 467, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_26 :
    b3b_03aa_odBoxOk 2
      ⟨467, 471, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_27 :
    b3b_03aa_odBoxOk 2
      ⟨471, 475, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_28 :
    b3b_03aa_odBoxOk 2
      ⟨475, 479, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_29 :
    b3b_03aa_odBoxOk 2
      ⟨479, 483, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_30 :
    b3b_03aa_odBoxOk 2
      ⟨483, 487, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_31 :
    b3b_03aa_odBoxOk 2
      ⟨487, 491, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_32 :
    b3b_03aa_odBoxOk 2
      ⟨491, 495, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_33 :
    b3b_03aa_odBoxOk 2
      ⟨495, 499, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_34 :
    b3b_03aa_odBoxOk 2
      ⟨499, 503, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_35 :
    b3b_03aa_odBoxOk 2
      ⟨503, 507, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_36 :
    b3b_03aa_odBoxOk 2
      ⟨507, 511, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_37 :
    b3b_03aa_odBoxOk 2
      ⟨511, 515, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_38 :
    b3b_03aa_odBoxOk 2
      ⟨515, 519, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_39 :
    b3b_03aa_odBoxOk 2
      ⟨519, 523, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_40 :
    b3b_03aa_odBoxOk 2
      ⟨523, 527, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_41 :
    b3b_03aa_odBoxOk 2
      ⟨527, 531, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_42 :
    b3b_03aa_odBoxOk 2
      ⟨531, 535, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_43 :
    b3b_03aa_odBoxOk 2
      ⟨535, 539, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_44 :
    b3b_03aa_odBoxOk 2
      ⟨539, 543, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_45 :
    b3b_03aa_odBoxOk 2
      ⟨543, 547, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_46 :
    b3b_03aa_odBoxOk 2
      ⟨547, 551, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_47 :
    b3b_03aa_odBoxOk 2
      ⟨551, 555, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_48 :
    b3b_03aa_odBoxOk 2
      ⟨555, 559, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_49 :
    b3b_03aa_odBoxOk 2
      ⟨559, 563, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_50 :
    b3b_03aa_odBoxOk 2
      ⟨563, 567, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_51 :
    b3b_03aa_odBoxOk 2
      ⟨567, 571, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_52 :
    b3b_03aa_odBoxOk 2
      ⟨571, 575, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_53 :
    b3b_03aa_odBoxOk 2
      ⟨575, 579, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_54 :
    b3b_03aa_odBoxOk 2
      ⟨579, 583, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_55 :
    b3b_03aa_odBoxOk 2
      ⟨583, 587, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_56 :
    b3b_03aa_odBoxOk 2
      ⟨587, 591, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_57 :
    b3b_03aa_odBoxOk 2
      ⟨591, 595, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_58 :
    b3b_03aa_odBoxOk 2
      ⟨595, 599, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_59 :
    b3b_03aa_odBoxOk 2
      ⟨599, 603, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_60 :
    b3b_03aa_odBoxOk 2
      ⟨603, 607, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_61 :
    b3b_03aa_odBoxOk 2
      ⟨607, 611, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_62 :
    b3b_03aa_odBoxOk 2
      ⟨611, 615, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_63 :
    b3b_03aa_odBoxOk 2
      ⟨615, 619, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_64 :
    b3b_03aa_odBoxOk 2
      ⟨619, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_65 :
    b3b_03aa_odBoxOk 2
      ⟨627, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_66 :
    b3b_03aa_odBoxOk 2
      ⟨635, 643, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_67 :
    b3b_03aa_odBoxOk 2
      ⟨643, 651, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_68 :
    b3b_03aa_odBoxOk 2
      ⟨651, 659, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_69 :
    b3b_03aa_odBoxOk 2
      ⟨659, 667, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_70 :
    b3b_03aa_odBoxOk 2
      ⟨667, 675, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_71 :
    b3b_03aa_odBoxOk 2
      ⟨675, 683, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_72 :
    b3b_03aa_odBoxOk 2
      ⟨683, 691, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_73 :
    b3b_03aa_odBoxOk 2
      ⟨691, 707, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_74 :
    b3b_03aa_odBoxOk 2
      ⟨707, 723, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_75 :
    b3b_03aa_odBoxOk 2
      ⟨723, 739, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_76 :
    b3b_03aa_odBoxOk 2
      ⟨739, 755, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_77 :
    b3b_03aa_odBoxOk 2
      ⟨755, 771, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_78 :
    b3b_03aa_odBoxOk 2
      ⟨771, 787, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_79 :
    b3b_03aa_odBoxOk 2
      ⟨787, 803, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_80 :
    b3b_03aa_odBoxOk 2
      ⟨803, 819, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_81 :
    b3b_03aa_odBoxOk 2
      ⟨819, 835, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_82 :
    b3b_03aa_odBoxOk 2
      ⟨835, 851, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_83 :
    b3b_03aa_odBoxOk 2
      ⟨851, 883, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_84 :
    b3b_03aa_odBoxOk 2
      ⟨883, 915, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_85 :
    b3b_03aa_odBoxOk 2
      ⟨915, 947, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_86 :
    b3b_03aa_odBoxOk 2
      ⟨947, 979, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_87 :
    b3b_03aa_odBoxOk 2
      ⟨979, 1011, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_88 :
    b3b_03aa_odBoxOk 2
      ⟨1011, 1043, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_89 :
    b3b_03aa_odBoxOk 2
      ⟨1043, 1075, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_90 :
    b3b_03aa_odBoxOk 2
      ⟨1075, 1107, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_91 :
    b3b_03aa_odBoxOk 2
      ⟨1107, 1139, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_92 :
    b3b_03aa_odBoxOk 2
      ⟨1139, 1171, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_93 :
    b3b_03aa_odBoxOk 2
      ⟨1171, 1203, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_94 :
    b3b_03aa_odBoxOk 2
      ⟨1203, 1235, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_95 :
    b3b_03aa_odBoxOk 2
      ⟨1235, 1299, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_96 :
    b3b_03aa_odBoxOk 2
      ⟨1299, 1363, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_97 :
    b3b_03aa_odBoxOk 2
      ⟨1363, 1427, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_98 :
    b3b_03aa_odBoxOk 2
      ⟨1427, 1491, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_99 :
    b3b_03aa_odBoxOk 2
      ⟨1491, 1555, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_100 :
    b3b_03aa_odBoxOk 2
      ⟨1555, 1619, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_101 :
    b3b_03aa_odBoxOk 2
      ⟨1619, 1683, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_102 :
    b3b_03aa_odBoxOk 2
      ⟨1683, 1747, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_103 :
    b3b_03aa_odBoxOk 2
      ⟨1747, 1811, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_104 :
    b3b_03aa_odBoxOk 2
      ⟨1811, 1875, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_105 :
    b3b_03aa_odBoxOk 2
      ⟨1875, 1939, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_106 :
    b3b_03aa_odBoxOk 2
      ⟨1939, 2067, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_107 :
    b3b_03aa_odBoxOk 2
      ⟨2067, 2195, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_108 :
    b3b_03aa_odBoxOk 2
      ⟨2195, 2323, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_109 :
    b3b_03aa_odBoxOk 2
      ⟨2323, 2451, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_110 :
    b3b_03aa_odBoxOk 2
      ⟨2451, 2579, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_111 :
    b3b_03aa_odBoxOk 2
      ⟨2579, 2707, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_112 :
    b3b_03aa_odBoxOk 2
      ⟨2707, 2835, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_113 :
    b3b_03aa_odBoxOk 2
      ⟨2835, 2963, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_114 :
    b3b_03aa_odBoxOk 2
      ⟨2963, 3219, 128, 25, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_115 :
    b3b_03aa_odBoxOk 2
      ⟨3219, 3475, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_116 :
    b3b_03aa_odBoxOk 2
      ⟨3475, 3731, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_117 :
    b3b_03aa_odBoxOk 2
      ⟨3731, 3987, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_118 :
    b3b_03aa_odBoxOk 2
      ⟨3987, 4243, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_119 :
    b3b_03aa_odBoxOk 2
      ⟨4243, 4499, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_120 :
    b3b_03aa_odBoxOk 2
      ⟨4499, 4755, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_121 :
    b3b_03aa_odBoxOk 2
      ⟨4755, 5011, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_122 :
    b3b_03aa_odBoxOk 2
      ⟨5011, 5523, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_123 :
    b3b_03aa_odBoxOk 2
      ⟨5523, 6035, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_124 :
    b3b_03aa_odBoxOk 2
      ⟨6035, 6144, 128, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_03aa_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_03aa_pPos b3b_03aa_pNeg b3b_03aa_pPosCol b3b_03aa_pNegCol
      5170 5184 12780 12795 10000 2
      48 1
      603 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_03aa_pPos b3b_03aa_pNeg b3b_03aa_pPosCol b3b_03aa_pNegCol
      5170 5184 12780 12795 10000 2
      48 1
      3 1 (b3b_03aa_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_59 <|
  hr
private theorem b3b_03aa_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_03aa_pPos b3b_03aa_pNeg b3b_03aa_pPosCol b3b_03aa_pNegCol
      5170 5184 12780 12795 10000 2
      48 1
      4499 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_03aa_pPos b3b_03aa_pNeg b3b_03aa_pPosCol b3b_03aa_pNegCol
      5170 5184 12780 12795 10000 2
      48 1
      603 128 (b3b_03aa_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_119 <|
  hr
private theorem b3b_03aa_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_03aa_pPos b3b_03aa_pNeg b3b_03aa_pPosCol b3b_03aa_pNegCol
      5170 5184 12780 12795 10000 2
      48 1
      4499 128 b3b_03aa_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_03aa_od2_124 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_03aa_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_03aa_pPos b3b_03aa_pNeg b3b_03aa_pPosCol b3b_03aa_pNegCol
      5170 5184 12780 12795 10000 2
      48 1
      3 1 b3b_03aa_od2_boxes = true :=
  b3b_03aa_od2_ok_s0 <|
  b3b_03aa_od2_ok_s1 <|
  b3b_03aa_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
