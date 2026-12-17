/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A03bbaCore

/-!
# Mixed Odd Chunk 3 for `[0.517525,0.517613]x[1.39825,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r2a_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2a_03bba_od3_0 :
    b6r2a_03bba_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_1 :
    b6r2a_03bba_odBoxOk 3
      ⟨257, 259, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_2 :
    b6r2a_03bba_odBoxOk 3
      ⟨259, 261, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_3 :
    b6r2a_03bba_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_4 :
    b6r2a_03bba_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_5 :
    b6r2a_03bba_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_6 :
    b6r2a_03bba_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_7 :
    b6r2a_03bba_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_8 :
    b6r2a_03bba_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_9 :
    b6r2a_03bba_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_10 :
    b6r2a_03bba_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_11 :
    b6r2a_03bba_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_12 :
    b6r2a_03bba_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_13 :
    b6r2a_03bba_odBoxOk 3
      ⟨281, 283, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_14 :
    b6r2a_03bba_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_15 :
    b6r2a_03bba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_16 :
    b6r2a_03bba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_17 :
    b6r2a_03bba_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_18 :
    b6r2a_03bba_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_19 :
    b6r2a_03bba_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_20 :
    b6r2a_03bba_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_21 :
    b6r2a_03bba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_22 :
    b6r2a_03bba_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_23 :
    b6r2a_03bba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_24 :
    b6r2a_03bba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_25 :
    b6r2a_03bba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_26 :
    b6r2a_03bba_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_27 :
    b6r2a_03bba_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_28 :
    b6r2a_03bba_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_29 :
    b6r2a_03bba_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_30 :
    b6r2a_03bba_odBoxOk 3
      ⟨587, 588, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_31 :
    b6r2a_03bba_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_32 :
    b6r2a_03bba_odBoxOk 3
      ⟨1177, 1178, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_33 :
    b6r2a_03bba_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_34 :
    b6r2a_03bba_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_35 :
    b6r2a_03bba_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_36 :
    b6r2a_03bba_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_37 :
    b6r2a_03bba_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_38 :
    b6r2a_03bba_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_39 :
    b6r2a_03bba_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_40 :
    b6r2a_03bba_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_41 :
    b6r2a_03bba_odBoxOk 3
      ⟨1186, 1187, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_42 :
    b6r2a_03bba_odBoxOk 3
      ⟨1187, 1188, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_43 :
    b6r2a_03bba_odBoxOk 3
      ⟨1188, 1189, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_44 :
    b6r2a_03bba_odBoxOk 3
      ⟨1189, 1190, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_45 :
    b6r2a_03bba_odBoxOk 3
      ⟨1190, 1191, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_46 :
    b6r2a_03bba_odBoxOk 3
      ⟨1191, 1192, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_47 :
    b6r2a_03bba_odBoxOk 3
      ⟨1192, 1193, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_48 :
    b6r2a_03bba_odBoxOk 3
      ⟨1193, 1194, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_49 :
    b6r2a_03bba_odBoxOk 3
      ⟨1194, 1195, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_50 :
    b6r2a_03bba_odBoxOk 3
      ⟨1195, 1196, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_51 :
    b6r2a_03bba_odBoxOk 3
      ⟨1196, 1197, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_52 :
    b6r2a_03bba_odBoxOk 3
      ⟨1197, 1198, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_53 :
    b6r2a_03bba_odBoxOk 3
      ⟨1198, 1199, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_54 :
    b6r2a_03bba_odBoxOk 3
      ⟨1199, 1200, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_55 :
    b6r2a_03bba_odBoxOk 3
      ⟨600, 601, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_56 :
    b6r2a_03bba_odBoxOk 3
      ⟨601, 602, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_57 :
    b6r2a_03bba_odBoxOk 3
      ⟨602, 603, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_58 :
    b6r2a_03bba_odBoxOk 3
      ⟨603, 604, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_59 :
    b6r2a_03bba_odBoxOk 3
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_60 :
    b6r2a_03bba_odBoxOk 3
      ⟨605, 606, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_61 :
    b6r2a_03bba_odBoxOk 3
      ⟨606, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_62 :
    b6r2a_03bba_odBoxOk 3
      ⟨607, 608, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_63 :
    b6r2a_03bba_odBoxOk 3
      ⟨608, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_64 :
    b6r2a_03bba_odBoxOk 3
      ⟨609, 610, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_65 :
    b6r2a_03bba_odBoxOk 3
      ⟨610, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_66 :
    b6r2a_03bba_odBoxOk 3
      ⟨611, 613, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_67 :
    b6r2a_03bba_odBoxOk 3
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_68 :
    b6r2a_03bba_odBoxOk 3
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_69 :
    b6r2a_03bba_odBoxOk 3
      ⟨617, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_70 :
    b6r2a_03bba_odBoxOk 3
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_71 :
    b6r2a_03bba_odBoxOk 3
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_72 :
    b6r2a_03bba_odBoxOk 3
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_73 :
    b6r2a_03bba_odBoxOk 3
      ⟨625, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_74 :
    b6r2a_03bba_odBoxOk 3
      ⟨627, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_75 :
    b6r2a_03bba_odBoxOk 3
      ⟨629, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_76 :
    b6r2a_03bba_odBoxOk 3
      ⟨631, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_77 :
    b6r2a_03bba_odBoxOk 3
      ⟨633, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_78 :
    b6r2a_03bba_odBoxOk 3
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_79 :
    b6r2a_03bba_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_80 :
    b6r2a_03bba_odBoxOk 3
      ⟨639, 643, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_81 :
    b6r2a_03bba_odBoxOk 3
      ⟨643, 647, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_82 :
    b6r2a_03bba_odBoxOk 3
      ⟨647, 651, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_83 :
    b6r2a_03bba_odBoxOk 3
      ⟨651, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_84 :
    b6r2a_03bba_odBoxOk 3
      ⟨655, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_85 :
    b6r2a_03bba_odBoxOk 3
      ⟨659, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_86 :
    b6r2a_03bba_odBoxOk 3
      ⟨663, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_87 :
    b6r2a_03bba_odBoxOk 3
      ⟨667, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_88 :
    b6r2a_03bba_odBoxOk 3
      ⟨671, 675, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_89 :
    b6r2a_03bba_odBoxOk 3
      ⟨675, 679, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_90 :
    b6r2a_03bba_odBoxOk 3
      ⟨679, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_91 :
    b6r2a_03bba_odBoxOk 3
      ⟨683, 687, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_92 :
    b6r2a_03bba_odBoxOk 3
      ⟨687, 691, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_93 :
    b6r2a_03bba_odBoxOk 3
      ⟨691, 695, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_94 :
    b6r2a_03bba_odBoxOk 3
      ⟨695, 699, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_95 :
    b6r2a_03bba_odBoxOk 3
      ⟨699, 703, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_96 :
    b6r2a_03bba_odBoxOk 3
      ⟨703, 707, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_97 :
    b6r2a_03bba_odBoxOk 3
      ⟨707, 711, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_98 :
    b6r2a_03bba_odBoxOk 3
      ⟨711, 715, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_99 :
    b6r2a_03bba_odBoxOk 3
      ⟨715, 719, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_100 :
    b6r2a_03bba_odBoxOk 3
      ⟨719, 723, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_101 :
    b6r2a_03bba_odBoxOk 3
      ⟨723, 727, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_102 :
    b6r2a_03bba_odBoxOk 3
      ⟨727, 731, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_103 :
    b6r2a_03bba_odBoxOk 3
      ⟨731, 735, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_104 :
    b6r2a_03bba_odBoxOk 3
      ⟨735, 739, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_105 :
    b6r2a_03bba_odBoxOk 3
      ⟨739, 743, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_106 :
    b6r2a_03bba_odBoxOk 3
      ⟨743, 747, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_107 :
    b6r2a_03bba_odBoxOk 3
      ⟨747, 751, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_108 :
    b6r2a_03bba_odBoxOk 3
      ⟨751, 755, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_109 :
    b6r2a_03bba_odBoxOk 3
      ⟨755, 759, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_110 :
    b6r2a_03bba_odBoxOk 3
      ⟨759, 763, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_111 :
    b6r2a_03bba_odBoxOk 3
      ⟨763, 767, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_112 :
    b6r2a_03bba_odBoxOk 3
      ⟨767, 771, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_113 :
    b6r2a_03bba_odBoxOk 3
      ⟨771, 775, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_114 :
    b6r2a_03bba_odBoxOk 3
      ⟨775, 779, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_115 :
    b6r2a_03bba_odBoxOk 3
      ⟨779, 783, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_116 :
    b6r2a_03bba_odBoxOk 3
      ⟨783, 787, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_117 :
    b6r2a_03bba_odBoxOk 3
      ⟨787, 791, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_118 :
    b6r2a_03bba_odBoxOk 3
      ⟨791, 795, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_119 :
    b6r2a_03bba_odBoxOk 3
      ⟨795, 799, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_120 :
    b6r2a_03bba_odBoxOk 3
      ⟨799, 803, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_121 :
    b6r2a_03bba_odBoxOk 3
      ⟨803, 807, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_122 :
    b6r2a_03bba_odBoxOk 3
      ⟨807, 811, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_123 :
    b6r2a_03bba_odBoxOk 3
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_124 :
    b6r2a_03bba_odBoxOk 3
      ⟨815, 819, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_125 :
    b6r2a_03bba_odBoxOk 3
      ⟨819, 823, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_126 :
    b6r2a_03bba_odBoxOk 3
      ⟨823, 827, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_127 :
    b6r2a_03bba_odBoxOk 3
      ⟨827, 831, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_128 :
    b6r2a_03bba_odBoxOk 3
      ⟨831, 835, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_129 :
    b6r2a_03bba_odBoxOk 3
      ⟨835, 839, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_130 :
    b6r2a_03bba_odBoxOk 3
      ⟨839, 843, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_131 :
    b6r2a_03bba_odBoxOk 3
      ⟨843, 847, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_132 :
    b6r2a_03bba_odBoxOk 3
      ⟨847, 851, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_133 :
    b6r2a_03bba_odBoxOk 3
      ⟨851, 855, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_134 :
    b6r2a_03bba_odBoxOk 3
      ⟨855, 859, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_135 :
    b6r2a_03bba_odBoxOk 3
      ⟨859, 863, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_136 :
    b6r2a_03bba_odBoxOk 3
      ⟨863, 867, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_137 :
    b6r2a_03bba_odBoxOk 3
      ⟨867, 871, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_138 :
    b6r2a_03bba_odBoxOk 3
      ⟨871, 875, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_139 :
    b6r2a_03bba_odBoxOk 3
      ⟨875, 879, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_140 :
    b6r2a_03bba_odBoxOk 3
      ⟨879, 883, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_141 :
    b6r2a_03bba_odBoxOk 3
      ⟨883, 887, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_142 :
    b6r2a_03bba_odBoxOk 3
      ⟨887, 891, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_143 :
    b6r2a_03bba_odBoxOk 3
      ⟨891, 895, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_144 :
    b6r2a_03bba_odBoxOk 3
      ⟨895, 899, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_145 :
    b6r2a_03bba_odBoxOk 3
      ⟨899, 903, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_146 :
    b6r2a_03bba_odBoxOk 3
      ⟨903, 907, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_147 :
    b6r2a_03bba_odBoxOk 3
      ⟨907, 911, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_148 :
    b6r2a_03bba_odBoxOk 3
      ⟨911, 915, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_149 :
    b6r2a_03bba_odBoxOk 3
      ⟨915, 919, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_150 :
    b6r2a_03bba_odBoxOk 3
      ⟨919, 923, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_151 :
    b6r2a_03bba_odBoxOk 3
      ⟨923, 927, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_152 :
    b6r2a_03bba_odBoxOk 3
      ⟨927, 931, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_153 :
    b6r2a_03bba_odBoxOk 3
      ⟨931, 935, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_154 :
    b6r2a_03bba_odBoxOk 3
      ⟨935, 939, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_155 :
    b6r2a_03bba_odBoxOk 3
      ⟨939, 943, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_156 :
    b6r2a_03bba_odBoxOk 3
      ⟨943, 947, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_157 :
    b6r2a_03bba_odBoxOk 3
      ⟨947, 951, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_158 :
    b6r2a_03bba_odBoxOk 3
      ⟨951, 955, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_159 :
    b6r2a_03bba_odBoxOk 3
      ⟨955, 959, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_160 :
    b6r2a_03bba_odBoxOk 3
      ⟨959, 963, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_161 :
    b6r2a_03bba_odBoxOk 3
      ⟨963, 967, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_162 :
    b6r2a_03bba_odBoxOk 3
      ⟨967, 971, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_163 :
    b6r2a_03bba_odBoxOk 3
      ⟨971, 975, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_164 :
    b6r2a_03bba_odBoxOk 3
      ⟨975, 979, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_165 :
    b6r2a_03bba_odBoxOk 3
      ⟨979, 983, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_166 :
    b6r2a_03bba_odBoxOk 3
      ⟨983, 987, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_167 :
    b6r2a_03bba_odBoxOk 3
      ⟨987, 991, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_168 :
    b6r2a_03bba_odBoxOk 3
      ⟨991, 995, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_169 :
    b6r2a_03bba_odBoxOk 3
      ⟨995, 999, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_170 :
    b6r2a_03bba_odBoxOk 3
      ⟨999, 1001, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_171 :
    b6r2a_03bba_odBoxOk 3
      ⟨1001, 1003, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_172 :
    b6r2a_03bba_odBoxOk 3
      ⟨1003, 1005, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_173 :
    b6r2a_03bba_odBoxOk 3
      ⟨1005, 1007, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_174 :
    b6r2a_03bba_odBoxOk 3
      ⟨1007, 1009, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_175 :
    b6r2a_03bba_odBoxOk 3
      ⟨1009, 1011, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_176 :
    b6r2a_03bba_odBoxOk 3
      ⟨1011, 1013, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_177 :
    b6r2a_03bba_odBoxOk 3
      ⟨1013, 1015, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_178 :
    b6r2a_03bba_odBoxOk 3
      ⟨1015, 1017, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_179 :
    b6r2a_03bba_odBoxOk 3
      ⟨1017, 1019, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_180 :
    b6r2a_03bba_odBoxOk 3
      ⟨1019, 1021, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_181 :
    b6r2a_03bba_odBoxOk 3
      ⟨1021, 1023, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_182 :
    b6r2a_03bba_odBoxOk 3
      ⟨1023, 1025, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_183 :
    b6r2a_03bba_odBoxOk 3
      ⟨1025, 1027, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_184 :
    b6r2a_03bba_odBoxOk 3
      ⟨1027, 1029, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_185 :
    b6r2a_03bba_odBoxOk 3
      ⟨1029, 1031, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_186 :
    b6r2a_03bba_odBoxOk 3
      ⟨1031, 1033, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_187 :
    b6r2a_03bba_odBoxOk 3
      ⟨1033, 1035, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_188 :
    b6r2a_03bba_odBoxOk 3
      ⟨1035, 1037, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_189 :
    b6r2a_03bba_odBoxOk 3
      ⟨1037, 1039, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_190 :
    b6r2a_03bba_odBoxOk 3
      ⟨1039, 1041, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_191 :
    b6r2a_03bba_odBoxOk 3
      ⟨1041, 1043, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_192 :
    b6r2a_03bba_odBoxOk 3
      ⟨1043, 1044, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_193 :
    b6r2a_03bba_odBoxOk 3
      ⟨1044, 1045, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_194 :
    b6r2a_03bba_odBoxOk 3
      ⟨1045, 1046, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_195 :
    b6r2a_03bba_odBoxOk 3
      ⟨1046, 1047, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_196 :
    b6r2a_03bba_odBoxOk 3
      ⟨1047, 1048, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_197 :
    b6r2a_03bba_odBoxOk 3
      ⟨1048, 1049, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_198 :
    b6r2a_03bba_odBoxOk 3
      ⟨1049, 1050, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_199 :
    b6r2a_03bba_odBoxOk 3
      ⟨1050, 1051, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_200 :
    b6r2a_03bba_odBoxOk 3
      ⟨1051, 1052, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_201 :
    b6r2a_03bba_odBoxOk 3
      ⟨1052, 1053, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_202 :
    b6r2a_03bba_odBoxOk 3
      ⟨1053, 1054, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_203 :
    b6r2a_03bba_odBoxOk 3
      ⟨1054, 1055, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_204 :
    b6r2a_03bba_odBoxOk 3
      ⟨1055, 1056, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_205 :
    b6r2a_03bba_odBoxOk 3
      ⟨1056, 1057, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_206 :
    b6r2a_03bba_odBoxOk 3
      ⟨1057, 1058, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_207 :
    b6r2a_03bba_odBoxOk 3
      ⟨1058, 1059, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_208 :
    b6r2a_03bba_odBoxOk 3
      ⟨1059, 1060, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_209 :
    b6r2a_03bba_odBoxOk 3
      ⟨1060, 1061, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_210 :
    b6r2a_03bba_odBoxOk 3
      ⟨1061, 1062, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_211 :
    b6r2a_03bba_odBoxOk 3
      ⟨531, 532, 64, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_212 :
    b6r2a_03bba_odBoxOk 3
      ⟨532, 533, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_213 :
    b6r2a_03bba_odBoxOk 3
      ⟨533, 534, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_214 :
    b6r2a_03bba_odBoxOk 3
      ⟨534, 535, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_215 :
    b6r2a_03bba_odBoxOk 3
      ⟨535, 536, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_216 :
    b6r2a_03bba_odBoxOk 3
      ⟨536, 537, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_217 :
    b6r2a_03bba_odBoxOk 3
      ⟨537, 538, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_218 :
    b6r2a_03bba_odBoxOk 3
      ⟨538, 539, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_219 :
    b6r2a_03bba_odBoxOk 3
      ⟨539, 540, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_220 :
    b6r2a_03bba_odBoxOk 3
      ⟨540, 541, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_221 :
    b6r2a_03bba_odBoxOk 3
      ⟨541, 542, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_222 :
    b6r2a_03bba_odBoxOk 3
      ⟨542, 543, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_223 :
    b6r2a_03bba_odBoxOk 3
      ⟨543, 544, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_224 :
    b6r2a_03bba_odBoxOk 3
      ⟨544, 545, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_225 :
    b6r2a_03bba_odBoxOk 3
      ⟨545, 546, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_226 :
    b6r2a_03bba_odBoxOk 3
      ⟨546, 547, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_227 :
    b6r2a_03bba_odBoxOk 3
      ⟨547, 548, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_228 :
    b6r2a_03bba_odBoxOk 3
      ⟨274, 275, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_229 :
    b6r2a_03bba_odBoxOk 3
      ⟨275, 276, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_230 :
    b6r2a_03bba_odBoxOk 3
      ⟨276, 277, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_231 :
    b6r2a_03bba_odBoxOk 3
      ⟨277, 278, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_232 :
    b6r2a_03bba_odBoxOk 3
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_233 :
    b6r2a_03bba_odBoxOk 3
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_234 :
    b6r2a_03bba_odBoxOk 3
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_235 :
    b6r2a_03bba_odBoxOk 3
      ⟨281, 282, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_236 :
    b6r2a_03bba_odBoxOk 3
      ⟨282, 283, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_237 :
    b6r2a_03bba_odBoxOk 3
      ⟨283, 284, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_238 :
    b6r2a_03bba_odBoxOk 3
      ⟨284, 285, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_239 :
    b6r2a_03bba_odBoxOk 3
      ⟨285, 286, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_240 :
    b6r2a_03bba_odBoxOk 3
      ⟨286, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_241 :
    b6r2a_03bba_odBoxOk 3
      ⟨287, 288, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_242 :
    b6r2a_03bba_odBoxOk 3
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_243 :
    b6r2a_03bba_odBoxOk 3
      ⟨289, 290, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_244 :
    b6r2a_03bba_odBoxOk 3
      ⟨145, 146, 16, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_245 :
    b6r2a_03bba_odBoxOk 3
      ⟨146, 147, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_246 :
    b6r2a_03bba_odBoxOk 3
      ⟨147, 148, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_247 :
    b6r2a_03bba_odBoxOk 3
      ⟨148, 149, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_248 :
    b6r2a_03bba_odBoxOk 3
      ⟨149, 150, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_249 :
    b6r2a_03bba_odBoxOk 3
      ⟨150, 151, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_250 :
    b6r2a_03bba_odBoxOk 3
      ⟨151, 152, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_251 :
    b6r2a_03bba_odBoxOk 3
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_252 :
    b6r2a_03bba_odBoxOk 3
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_253 :
    b6r2a_03bba_odBoxOk 3
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_254 :
    b6r2a_03bba_odBoxOk 3
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_255 :
    b6r2a_03bba_odBoxOk 3
      ⟨156, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_256 :
    b6r2a_03bba_odBoxOk 3
      ⟨157, 158, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_257 :
    b6r2a_03bba_odBoxOk 3
      ⟨158, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_258 :
    b6r2a_03bba_odBoxOk 3
      ⟨159, 160, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_259 :
    b6r2a_03bba_odBoxOk 3
      ⟨160, 161, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_260 :
    b6r2a_03bba_odBoxOk 3
      ⟨161, 162, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_261 :
    b6r2a_03bba_odBoxOk 3
      ⟨81, 82, 8, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_262 :
    b6r2a_03bba_odBoxOk 3
      ⟨82, 83, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_263 :
    b6r2a_03bba_odBoxOk 3
      ⟨83, 84, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_264 :
    b6r2a_03bba_odBoxOk 3
      ⟨84, 85, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_265 :
    b6r2a_03bba_odBoxOk 3
      ⟨85, 86, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_266 :
    b6r2a_03bba_odBoxOk 3
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_267 :
    b6r2a_03bba_odBoxOk 3
      ⟨87, 88, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_268 :
    b6r2a_03bba_odBoxOk 3
      ⟨88, 89, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_269 :
    b6r2a_03bba_odBoxOk 3
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_270 :
    b6r2a_03bba_odBoxOk 3
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_271 :
    b6r2a_03bba_odBoxOk 3
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_272 :
    b6r2a_03bba_odBoxOk 3
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_273 :
    b6r2a_03bba_odBoxOk 3
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_274 :
    b6r2a_03bba_odBoxOk 3
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_275 :
    b6r2a_03bba_odBoxOk 3
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_276 :
    b6r2a_03bba_odBoxOk 3
      ⟨96, 97, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_277 :
    b6r2a_03bba_odBoxOk 3
      ⟨97, 99, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_278 :
    b6r2a_03bba_odBoxOk 3
      ⟨99, 101, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_279 :
    b6r2a_03bba_odBoxOk 3
      ⟨101, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_280 :
    b6r2a_03bba_odBoxOk 3
      ⟨103, 105, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_281 :
    b6r2a_03bba_odBoxOk 3
      ⟨105, 107, 8, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_282 :
    b6r2a_03bba_odBoxOk 3
      ⟨107, 109, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_283 :
    b6r2a_03bba_odBoxOk 3
      ⟨109, 111, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_284 :
    b6r2a_03bba_odBoxOk 3
      ⟨111, 113, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_285 :
    b6r2a_03bba_odBoxOk 3
      ⟨113, 115, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_286 :
    b6r2a_03bba_odBoxOk 3
      ⟨115, 117, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_287 :
    b6r2a_03bba_odBoxOk 3
      ⟨117, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_288 :
    b6r2a_03bba_odBoxOk 3
      ⟨119, 121, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_289 :
    b6r2a_03bba_odBoxOk 3
      ⟨121, 123, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_290 :
    b6r2a_03bba_odBoxOk 3
      ⟨123, 125, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_291 :
    b6r2a_03bba_odBoxOk 3
      ⟨125, 127, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_292 :
    b6r2a_03bba_odBoxOk 3
      ⟨127, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_293 :
    b6r2a_03bba_odBoxOk 3
      ⟨129, 133, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_294 :
    b6r2a_03bba_odBoxOk 3
      ⟨133, 137, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_295 :
    b6r2a_03bba_odBoxOk 3
      ⟨137, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_296 :
    b6r2a_03bba_odBoxOk 3
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_297 :
    b6r2a_03bba_odBoxOk 3
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_298 :
    b6r2a_03bba_odBoxOk 3
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_299 :
    b6r2a_03bba_odBoxOk 3
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_300 :
    b6r2a_03bba_odBoxOk 3
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_301 :
    b6r2a_03bba_odBoxOk 3
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_302 :
    b6r2a_03bba_odBoxOk 3
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_303 :
    b6r2a_03bba_odBoxOk 3
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_304 :
    b6r2a_03bba_odBoxOk 3
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_305 :
    b6r2a_03bba_odBoxOk 3
      ⟨177, 181, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_306 :
    b6r2a_03bba_odBoxOk 3
      ⟨181, 185, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_307 :
    b6r2a_03bba_odBoxOk 3
      ⟨185, 189, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_308 :
    b6r2a_03bba_odBoxOk 3
      ⟨189, 193, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_309 :
    b6r2a_03bba_odBoxOk 3
      ⟨193, 201, 8, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_310 :
    b6r2a_03bba_odBoxOk 3
      ⟨201, 209, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_311 :
    b6r2a_03bba_odBoxOk 3
      ⟨209, 217, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_312 :
    b6r2a_03bba_odBoxOk 3
      ⟨217, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_313 :
    b6r2a_03bba_odBoxOk 3
      ⟨225, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_314 :
    b6r2a_03bba_odBoxOk 3
      ⟨233, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_315 :
    b6r2a_03bba_odBoxOk 3
      ⟨241, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_316 :
    b6r2a_03bba_odBoxOk 3
      ⟨249, 257, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_317 :
    b6r2a_03bba_odBoxOk 3
      ⟨257, 265, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_318 :
    b6r2a_03bba_odBoxOk 3
      ⟨265, 273, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_319 :
    b6r2a_03bba_odBoxOk 3
      ⟨273, 281, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_320 :
    b6r2a_03bba_odBoxOk 3
      ⟨281, 289, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_321 :
    b6r2a_03bba_odBoxOk 3
      ⟨289, 297, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_322 :
    b6r2a_03bba_odBoxOk 3
      ⟨297, 305, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_323 :
    b6r2a_03bba_odBoxOk 3
      ⟨305, 313, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_324 :
    b6r2a_03bba_odBoxOk 3
      ⟨313, 321, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_325 :
    b6r2a_03bba_odBoxOk 3
      ⟨321, 329, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_326 :
    b6r2a_03bba_odBoxOk 3
      ⟨329, 345, 8, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_327 :
    b6r2a_03bba_odBoxOk 3
      ⟨345, 361, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_328 :
    b6r2a_03bba_odBoxOk 3
      ⟨722, 745, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_329 :
    b6r2a_03bba_odBoxOk 3
      ⟨745, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bba_pPos b6r2a_03bba_pNeg b6r2a_03bba_pPosCol b6r2a_03bba_pNegCol
      41402 41409 111860 111880 80000 3
      48 1
      605 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bba_pPos b6r2a_03bba_pNeg b6r2a_03bba_pPosCol b6r2a_03bba_pNegCol
      41402 41409 111860 111880 80000 3
      48 1
      4 1 (b6r2a_03bba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_59 <|
  hr
private theorem b6r2a_03bba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bba_pPos b6r2a_03bba_pNeg b6r2a_03bba_pPosCol b6r2a_03bba_pNegCol
      41402 41409 111860 111880 80000 3
      48 1
      799 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bba_pPos b6r2a_03bba_pNeg b6r2a_03bba_pPosCol b6r2a_03bba_pNegCol
      41402 41409 111860 111880 80000 3
      48 1
      605 128 (b6r2a_03bba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_119 <|
  hr
private theorem b6r2a_03bba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bba_pPos b6r2a_03bba_pNeg b6r2a_03bba_pPosCol b6r2a_03bba_pNegCol
      41402 41409 111860 111880 80000 3
      48 1
      1019 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bba_pPos b6r2a_03bba_pNeg b6r2a_03bba_pPosCol b6r2a_03bba_pNegCol
      41402 41409 111860 111880 80000 3
      48 1
      799 128 (b6r2a_03bba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_179 <|
  hr
private theorem b6r2a_03bba_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bba_pPos b6r2a_03bba_pNeg b6r2a_03bba_pPosCol b6r2a_03bba_pNegCol
      41402 41409 111860 111880 80000 3
      48 1
      286 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bba_pPos b6r2a_03bba_pNeg b6r2a_03bba_pPosCol b6r2a_03bba_pNegCol
      41402 41409 111860 111880 80000 3
      48 1
      1019 128 (b6r2a_03bba_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_239 <|
  hr
private theorem b6r2a_03bba_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bba_pPos b6r2a_03bba_pNeg b6r2a_03bba_pPosCol b6r2a_03bba_pNegCol
      41402 41409 111860 111880 80000 3
      48 1
      157 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bba_pPos b6r2a_03bba_pNeg b6r2a_03bba_pPosCol b6r2a_03bba_pNegCol
      41402 41409 111860 111880 80000 3
      48 1
      286 32 (b6r2a_03bba_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_299 <|
  hr
private theorem b6r2a_03bba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bba_pPos b6r2a_03bba_pNeg b6r2a_03bba_pPosCol b6r2a_03bba_pNegCol
      41402 41409 111860 111880 80000 3
      48 1
      157 8 b6r2a_03bba_od3_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bba_od3_329 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2a_03bba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bba_pPos b6r2a_03bba_pNeg b6r2a_03bba_pPosCol b6r2a_03bba_pNegCol
      41402 41409 111860 111880 80000 3
      48 1
      4 1 b6r2a_03bba_od3_boxes = true :=
  b6r2a_03bba_od3_ok_s0 <|
  b6r2a_03bba_od3_ok_s1 <|
  b6r2a_03bba_od3_ok_s2 <|
  b6r2a_03bba_od3_ok_s3 <|
  b6r2a_03bba_od3_ok_s4 <|
  b6r2a_03bba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
