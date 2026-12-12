/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0807baCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.51675]x[1.3995,1.4]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t08_07ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_07ba_od3_0 :
    m9t08_07ba_odBoxOk 3
      ⟨256, 257, 64, 56, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_1 :
    m9t08_07ba_odBoxOk 3
      ⟨257, 259, 64, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_2 :
    m9t08_07ba_odBoxOk 3
      ⟨259, 261, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_3 :
    m9t08_07ba_odBoxOk 3
      ⟨261, 263, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_4 :
    m9t08_07ba_odBoxOk 3
      ⟨263, 265, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_5 :
    m9t08_07ba_odBoxOk 3
      ⟨265, 267, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_6 :
    m9t08_07ba_odBoxOk 3
      ⟨267, 269, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_7 :
    m9t08_07ba_odBoxOk 3
      ⟨269, 271, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_8 :
    m9t08_07ba_odBoxOk 3
      ⟨271, 273, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_9 :
    m9t08_07ba_odBoxOk 3
      ⟨273, 275, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_10 :
    m9t08_07ba_odBoxOk 3
      ⟨275, 277, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_11 :
    m9t08_07ba_odBoxOk 3
      ⟨277, 279, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_12 :
    m9t08_07ba_odBoxOk 3
      ⟨279, 281, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_13 :
    m9t08_07ba_odBoxOk 3
      ⟨281, 283, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_14 :
    m9t08_07ba_odBoxOk 3
      ⟨283, 285, 64, 56, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_15 :
    m9t08_07ba_odBoxOk 3
      ⟨285, 287, 64, 56, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_16 :
    m9t08_07ba_odBoxOk 3
      ⟨287, 289, 64, 56, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_17 :
    m9t08_07ba_odBoxOk 3
      ⟨578, 579, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_18 :
    m9t08_07ba_odBoxOk 3
      ⟨579, 580, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_19 :
    m9t08_07ba_odBoxOk 3
      ⟨580, 581, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_20 :
    m9t08_07ba_odBoxOk 3
      ⟨581, 582, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_21 :
    m9t08_07ba_odBoxOk 3
      ⟨582, 583, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_22 :
    m9t08_07ba_odBoxOk 3
      ⟨583, 584, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_23 :
    m9t08_07ba_odBoxOk 3
      ⟨584, 585, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_24 :
    m9t08_07ba_odBoxOk 3
      ⟨585, 586, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_25 :
    m9t08_07ba_odBoxOk 3
      ⟨586, 587, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_26 :
    m9t08_07ba_odBoxOk 3
      ⟨587, 588, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_27 :
    m9t08_07ba_odBoxOk 3
      ⟨588, 589, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_28 :
    m9t08_07ba_odBoxOk 3
      ⟨589, 590, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_29 :
    m9t08_07ba_odBoxOk 3
      ⟨590, 591, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_30 :
    m9t08_07ba_odBoxOk 3
      ⟨591, 592, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_31 :
    m9t08_07ba_odBoxOk 3
      ⟨592, 593, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_32 :
    m9t08_07ba_odBoxOk 3
      ⟨593, 594, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_33 :
    m9t08_07ba_odBoxOk 3
      ⟨594, 595, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_34 :
    m9t08_07ba_odBoxOk 3
      ⟨595, 596, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_35 :
    m9t08_07ba_odBoxOk 3
      ⟨596, 597, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_36 :
    m9t08_07ba_odBoxOk 3
      ⟨597, 598, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_37 :
    m9t08_07ba_odBoxOk 3
      ⟨598, 599, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_38 :
    m9t08_07ba_odBoxOk 3
      ⟨599, 600, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_39 :
    m9t08_07ba_odBoxOk 3
      ⟨600, 601, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_40 :
    m9t08_07ba_odBoxOk 3
      ⟨601, 602, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_41 :
    m9t08_07ba_odBoxOk 3
      ⟨602, 603, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_42 :
    m9t08_07ba_odBoxOk 3
      ⟨603, 605, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_43 :
    m9t08_07ba_odBoxOk 3
      ⟨605, 607, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_44 :
    m9t08_07ba_odBoxOk 3
      ⟨607, 609, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_45 :
    m9t08_07ba_odBoxOk 3
      ⟨609, 611, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_46 :
    m9t08_07ba_odBoxOk 3
      ⟨611, 613, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_47 :
    m9t08_07ba_odBoxOk 3
      ⟨613, 615, 128, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_48 :
    m9t08_07ba_odBoxOk 3
      ⟨615, 617, 128, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_49 :
    m9t08_07ba_odBoxOk 3
      ⟨617, 619, 128, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_50 :
    m9t08_07ba_odBoxOk 3
      ⟨619, 623, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_51 :
    m9t08_07ba_odBoxOk 3
      ⟨623, 627, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_52 :
    m9t08_07ba_odBoxOk 3
      ⟨627, 631, 128, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_53 :
    m9t08_07ba_odBoxOk 3
      ⟨631, 635, 128, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_54 :
    m9t08_07ba_odBoxOk 3
      ⟨635, 639, 128, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_55 :
    m9t08_07ba_odBoxOk 3
      ⟨639, 643, 128, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_56 :
    m9t08_07ba_odBoxOk 3
      ⟨643, 647, 128, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_57 :
    m9t08_07ba_odBoxOk 3
      ⟨647, 651, 128, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_58 :
    m9t08_07ba_odBoxOk 3
      ⟨651, 655, 128, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_59 :
    m9t08_07ba_odBoxOk 3
      ⟨655, 663, 128, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_60 :
    m9t08_07ba_odBoxOk 3
      ⟨663, 671, 128, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_61 :
    m9t08_07ba_odBoxOk 3
      ⟨671, 679, 128, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_62 :
    m9t08_07ba_odBoxOk 3
      ⟨679, 687, 128, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_63 :
    m9t08_07ba_odBoxOk 3
      ⟨687, 695, 128, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_64 :
    m9t08_07ba_odBoxOk 3
      ⟨695, 703, 128, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_65 :
    m9t08_07ba_odBoxOk 3
      ⟨703, 711, 128, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_66 :
    m9t08_07ba_odBoxOk 3
      ⟨711, 719, 128, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_67 :
    m9t08_07ba_odBoxOk 3
      ⟨719, 727, 128, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_68 :
    m9t08_07ba_odBoxOk 3
      ⟨727, 735, 128, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_69 :
    m9t08_07ba_odBoxOk 3
      ⟨735, 743, 128, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_70 :
    m9t08_07ba_odBoxOk 3
      ⟨743, 751, 128, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_71 :
    m9t08_07ba_odBoxOk 3
      ⟨751, 767, 128, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_72 :
    m9t08_07ba_odBoxOk 3
      ⟨767, 783, 128, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_73 :
    m9t08_07ba_odBoxOk 3
      ⟨783, 799, 128, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_74 :
    m9t08_07ba_odBoxOk 3
      ⟨799, 815, 128, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_75 :
    m9t08_07ba_odBoxOk 3
      ⟨815, 831, 128, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_76 :
    m9t08_07ba_odBoxOk 3
      ⟨831, 847, 128, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_77 :
    m9t08_07ba_odBoxOk 3
      ⟨847, 863, 128, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_78 :
    m9t08_07ba_odBoxOk 3
      ⟨863, 879, 128, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_79 :
    m9t08_07ba_odBoxOk 3
      ⟨879, 895, 128, 54, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_80 :
    m9t08_07ba_odBoxOk 3
      ⟨895, 911, 128, 54, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_81 :
    m9t08_07ba_odBoxOk 3
      ⟨911, 927, 128, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_82 :
    m9t08_07ba_odBoxOk 3
      ⟨927, 943, 128, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_83 :
    m9t08_07ba_odBoxOk 3
      ⟨943, 959, 128, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_84 :
    m9t08_07ba_odBoxOk 3
      ⟨959, 975, 128, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_85 :
    m9t08_07ba_odBoxOk 3
      ⟨975, 991, 128, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_86 :
    m9t08_07ba_odBoxOk 3
      ⟨991, 1007, 128, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_87 :
    m9t08_07ba_odBoxOk 3
      ⟨1007, 1023, 128, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_88 :
    m9t08_07ba_odBoxOk 3
      ⟨1023, 1039, 128, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_89 :
    m9t08_07ba_odBoxOk 3
      ⟨1039, 1055, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_90 :
    m9t08_07ba_odBoxOk 3
      ⟨1055, 1071, 128, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_91 :
    m9t08_07ba_odBoxOk 3
      ⟨1071, 1087, 128, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_92 :
    m9t08_07ba_odBoxOk 3
      ⟨1087, 1103, 128, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_93 :
    m9t08_07ba_odBoxOk 3
      ⟨1103, 1119, 128, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_94 :
    m9t08_07ba_odBoxOk 3
      ⟨1119, 1135, 128, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_95 :
    m9t08_07ba_odBoxOk 3
      ⟨1135, 1151, 128, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_96 :
    m9t08_07ba_odBoxOk 3
      ⟨1151, 1167, 128, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_97 :
    m9t08_07ba_odBoxOk 3
      ⟨1167, 1183, 128, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_98 :
    m9t08_07ba_odBoxOk 3
      ⟨1183, 1199, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_99 :
    m9t08_07ba_odBoxOk 3
      ⟨1199, 1215, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_100 :
    m9t08_07ba_odBoxOk 3
      ⟨1215, 1231, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_101 :
    m9t08_07ba_odBoxOk 3
      ⟨1231, 1247, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_102 :
    m9t08_07ba_odBoxOk 3
      ⟨1247, 1263, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_103 :
    m9t08_07ba_odBoxOk 3
      ⟨1263, 1279, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_104 :
    m9t08_07ba_odBoxOk 3
      ⟨1279, 1295, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_105 :
    m9t08_07ba_odBoxOk 3
      ⟨1295, 1311, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_106 :
    m9t08_07ba_odBoxOk 3
      ⟨1311, 1327, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_107 :
    m9t08_07ba_odBoxOk 3
      ⟨1327, 1343, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_108 :
    m9t08_07ba_odBoxOk 3
      ⟨1343, 1359, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_109 :
    m9t08_07ba_odBoxOk 3
      ⟨1359, 1367, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_110 :
    m9t08_07ba_odBoxOk 3
      ⟨1367, 1375, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_111 :
    m9t08_07ba_odBoxOk 3
      ⟨1375, 1383, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_112 :
    m9t08_07ba_odBoxOk 3
      ⟨1383, 1391, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_113 :
    m9t08_07ba_odBoxOk 3
      ⟨1391, 1399, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_114 :
    m9t08_07ba_odBoxOk 3
      ⟨1399, 1407, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_115 :
    m9t08_07ba_odBoxOk 3
      ⟨1407, 1415, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_116 :
    m9t08_07ba_odBoxOk 3
      ⟨1415, 1423, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_117 :
    m9t08_07ba_odBoxOk 3
      ⟨1423, 1431, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_118 :
    m9t08_07ba_odBoxOk 3
      ⟨1431, 1439, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_119 :
    m9t08_07ba_odBoxOk 3
      ⟨1439, 1447, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_120 :
    m9t08_07ba_odBoxOk 3
      ⟨1447, 1455, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_121 :
    m9t08_07ba_odBoxOk 3
      ⟨1455, 1463, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_122 :
    m9t08_07ba_odBoxOk 3
      ⟨1463, 1467, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_123 :
    m9t08_07ba_odBoxOk 3
      ⟨1467, 1471, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_124 :
    m9t08_07ba_odBoxOk 3
      ⟨1471, 1475, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_125 :
    m9t08_07ba_odBoxOk 3
      ⟨1475, 1479, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_126 :
    m9t08_07ba_odBoxOk 3
      ⟨1479, 1483, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_127 :
    m9t08_07ba_odBoxOk 3
      ⟨1483, 1487, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_128 :
    m9t08_07ba_odBoxOk 3
      ⟨1487, 1491, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_129 :
    m9t08_07ba_odBoxOk 3
      ⟨1491, 1495, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_130 :
    m9t08_07ba_odBoxOk 3
      ⟨1495, 1497, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_131 :
    m9t08_07ba_odBoxOk 3
      ⟨1497, 1499, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_132 :
    m9t08_07ba_odBoxOk 3
      ⟨1499, 1501, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_133 :
    m9t08_07ba_odBoxOk 3
      ⟨1501, 1503, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_134 :
    m9t08_07ba_odBoxOk 3
      ⟨1503, 1505, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_135 :
    m9t08_07ba_odBoxOk 3
      ⟨1505, 1507, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_136 :
    m9t08_07ba_odBoxOk 3
      ⟨1507, 1509, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_137 :
    m9t08_07ba_odBoxOk 3
      ⟨1509, 1511, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_138 :
    m9t08_07ba_odBoxOk 3
      ⟨1511, 1513, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_139 :
    m9t08_07ba_odBoxOk 3
      ⟨1513, 1515, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_140 :
    m9t08_07ba_odBoxOk 3
      ⟨1515, 1517, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_141 :
    m9t08_07ba_odBoxOk 3
      ⟨1517, 1521, 128, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_142 :
    m9t08_07ba_odBoxOk 3
      ⟨1521, 1525, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_143 :
    m9t08_07ba_odBoxOk 3
      ⟨1525, 1529, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_144 :
    m9t08_07ba_odBoxOk 3
      ⟨1529, 1533, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_145 :
    m9t08_07ba_odBoxOk 3
      ⟨1533, 1537, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_146 :
    m9t08_07ba_odBoxOk 3
      ⟨1537, 1541, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_147 :
    m9t08_07ba_odBoxOk 3
      ⟨1541, 1545, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_148 :
    m9t08_07ba_odBoxOk 3
      ⟨1545, 1549, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_149 :
    m9t08_07ba_odBoxOk 3
      ⟨1549, 1557, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_150 :
    m9t08_07ba_odBoxOk 3
      ⟨1557, 1565, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_151 :
    m9t08_07ba_odBoxOk 3
      ⟨1565, 1573, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_152 :
    m9t08_07ba_odBoxOk 3
      ⟨1573, 1581, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_153 :
    m9t08_07ba_odBoxOk 3
      ⟨1581, 1589, 128, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_154 :
    m9t08_07ba_odBoxOk 3
      ⟨1589, 1597, 128, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_155 :
    m9t08_07ba_odBoxOk 3
      ⟨1597, 1605, 128, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_156 :
    m9t08_07ba_odBoxOk 3
      ⟨1605, 1613, 128, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_157 :
    m9t08_07ba_odBoxOk 3
      ⟨1613, 1621, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_158 :
    m9t08_07ba_odBoxOk 3
      ⟨1621, 1637, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_159 :
    m9t08_07ba_odBoxOk 3
      ⟨1637, 1653, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_160 :
    m9t08_07ba_odBoxOk 3
      ⟨1653, 1669, 128, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_161 :
    m9t08_07ba_odBoxOk 3
      ⟨1669, 1685, 128, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_162 :
    m9t08_07ba_odBoxOk 3
      ⟨1685, 1701, 128, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_163 :
    m9t08_07ba_odBoxOk 3
      ⟨1701, 1717, 128, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_164 :
    m9t08_07ba_odBoxOk 3
      ⟨1717, 1733, 128, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_165 :
    m9t08_07ba_odBoxOk 3
      ⟨1733, 1749, 128, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_166 :
    m9t08_07ba_odBoxOk 3
      ⟨1749, 1765, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_167 :
    m9t08_07ba_odBoxOk 3
      ⟨1765, 1781, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_168 :
    m9t08_07ba_odBoxOk 3
      ⟨1781, 1797, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_169 :
    m9t08_07ba_odBoxOk 3
      ⟨1797, 1829, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_170 :
    m9t08_07ba_odBoxOk 3
      ⟨1829, 1861, 128, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_171 :
    m9t08_07ba_odBoxOk 3
      ⟨1861, 1893, 128, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_172 :
    m9t08_07ba_odBoxOk 3
      ⟨1893, 1925, 128, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_173 :
    m9t08_07ba_odBoxOk 3
      ⟨1925, 1957, 128, 45, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_174 :
    m9t08_07ba_odBoxOk 3
      ⟨1957, 1989, 128, 45, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_175 :
    m9t08_07ba_odBoxOk 3
      ⟨1989, 2021, 128, 45, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_176 :
    m9t08_07ba_odBoxOk 3
      ⟨2021, 2053, 128, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_177 :
    m9t08_07ba_odBoxOk 3
      ⟨2053, 2085, 128, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_178 :
    m9t08_07ba_odBoxOk 3
      ⟨2085, 2117, 128, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_179 :
    m9t08_07ba_odBoxOk 3
      ⟨2117, 2149, 128, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_180 :
    m9t08_07ba_odBoxOk 3
      ⟨2149, 2181, 128, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_181 :
    m9t08_07ba_odBoxOk 3
      ⟨2181, 2213, 128, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_182 :
    m9t08_07ba_odBoxOk 3
      ⟨2213, 2277, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_183 :
    m9t08_07ba_odBoxOk 3
      ⟨2277, 2341, 128, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_184 :
    m9t08_07ba_odBoxOk 3
      ⟨2341, 2405, 128, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_185 :
    m9t08_07ba_odBoxOk 3
      ⟨2405, 2469, 128, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_186 :
    m9t08_07ba_odBoxOk 3
      ⟨2469, 2533, 128, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_187 :
    m9t08_07ba_odBoxOk 3
      ⟨2533, 2597, 128, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_188 :
    m9t08_07ba_odBoxOk 3
      ⟨2597, 2661, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_189 :
    m9t08_07ba_odBoxOk 3
      ⟨2661, 2725, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_190 :
    m9t08_07ba_odBoxOk 3
      ⟨2725, 2789, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_191 :
    m9t08_07ba_odBoxOk 3
      ⟨2789, 2853, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_192 :
    m9t08_07ba_odBoxOk 3
      ⟨2853, 2917, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_193 :
    m9t08_07ba_odBoxOk 3
      ⟨2917, 2981, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_194 :
    m9t08_07ba_odBoxOk 3
      ⟨2981, 3045, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_195 :
    m9t08_07ba_odBoxOk 3
      ⟨3045, 3173, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_196 :
    m9t08_07ba_odBoxOk 3
      ⟨3173, 3301, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_197 :
    m9t08_07ba_odBoxOk 3
      ⟨3301, 3429, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_198 :
    m9t08_07ba_odBoxOk 3
      ⟨3429, 3557, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_199 :
    m9t08_07ba_odBoxOk 3
      ⟨3557, 3685, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_200 :
    m9t08_07ba_odBoxOk 3
      ⟨3685, 3813, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_201 :
    m9t08_07ba_odBoxOk 3
      ⟨3813, 3941, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_202 :
    m9t08_07ba_odBoxOk 3
      ⟨3941, 4069, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_203 :
    m9t08_07ba_odBoxOk 3
      ⟨4069, 4197, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_204 :
    m9t08_07ba_odBoxOk 3
      ⟨4197, 4325, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_205 :
    m9t08_07ba_odBoxOk 3
      ⟨4325, 4453, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_206 :
    m9t08_07ba_odBoxOk 3
      ⟨4453, 4581, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_207 :
    m9t08_07ba_odBoxOk 3
      ⟨4581, 4709, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_208 :
    m9t08_07ba_odBoxOk 3
      ⟨4709, 4965, 128, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_209 :
    m9t08_07ba_odBoxOk 3
      ⟨4965, 5221, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_210 :
    m9t08_07ba_odBoxOk 3
      ⟨5221, 5477, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_211 :
    m9t08_07ba_odBoxOk 3
      ⟨5477, 5733, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_212 :
    m9t08_07ba_odBoxOk 3
      ⟨5733, 5989, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_213 :
    m9t08_07ba_odBoxOk 3
      ⟨5989, 6245, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_214 :
    m9t08_07ba_odBoxOk 3
      ⟨6245, 6501, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_215 :
    m9t08_07ba_odBoxOk 3
      ⟨6501, 6757, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_216 :
    m9t08_07ba_odBoxOk 3
      ⟨6757, 7013, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_217 :
    m9t08_07ba_odBoxOk 3
      ⟨7013, 7269, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_218 :
    m9t08_07ba_odBoxOk 3
      ⟨7269, 7680, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_07ba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07ba_pPos m9t08_07ba_pNeg m9t08_07ba_pPosCol m9t08_07ba_pNegCol
      2066 2067 5598 5600 4000 3
      60 1
      663 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07ba_pPos m9t08_07ba_pNeg m9t08_07ba_pPosCol m9t08_07ba_pNegCol
      2066 2067 5598 5600 4000 3
      60 1
      4 1 (m9t08_07ba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_59 <|
  hr
private theorem m9t08_07ba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07ba_pPos m9t08_07ba_pNeg m9t08_07ba_pPosCol m9t08_07ba_pNegCol
      2066 2067 5598 5600 4000 3
      60 1
      1447 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07ba_pPos m9t08_07ba_pNeg m9t08_07ba_pPosCol m9t08_07ba_pNegCol
      2066 2067 5598 5600 4000 3
      60 1
      663 128 (m9t08_07ba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_119 <|
  hr
private theorem m9t08_07ba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07ba_pPos m9t08_07ba_pNeg m9t08_07ba_pPosCol m9t08_07ba_pNegCol
      2066 2067 5598 5600 4000 3
      60 1
      2149 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07ba_pPos m9t08_07ba_pNeg m9t08_07ba_pPosCol m9t08_07ba_pNegCol
      2066 2067 5598 5600 4000 3
      60 1
      1447 128 (m9t08_07ba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_179 <|
  hr
private theorem m9t08_07ba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07ba_pPos m9t08_07ba_pNeg m9t08_07ba_pPosCol m9t08_07ba_pNegCol
      2066 2067 5598 5600 4000 3
      60 1
      2149 128 m9t08_07ba_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_07ba_od3_218 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_07ba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_07ba_pPos m9t08_07ba_pNeg m9t08_07ba_pPosCol m9t08_07ba_pNegCol
      2066 2067 5598 5600 4000 3
      60 1
      4 1 m9t08_07ba_od3_boxes = true :=
  m9t08_07ba_od3_ok_s0 <|
  m9t08_07ba_od3_ok_s1 <|
  m9t08_07ba_od3_ok_s2 <|
  m9t08_07ba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
