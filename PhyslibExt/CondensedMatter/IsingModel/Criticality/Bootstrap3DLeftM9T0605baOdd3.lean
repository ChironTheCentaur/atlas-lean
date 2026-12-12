/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0605baCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.51675]x[1.3945,1.395]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t06_05ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_05ba_od3_0 :
    m9t06_05ba_odBoxOk 3
      ⟨256, 257, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_1 :
    m9t06_05ba_odBoxOk 3
      ⟨257, 258, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_2 :
    m9t06_05ba_odBoxOk 3
      ⟨129, 130, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_3 :
    m9t06_05ba_odBoxOk 3
      ⟨130, 131, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_4 :
    m9t06_05ba_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_5 :
    m9t06_05ba_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_6 :
    m9t06_05ba_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_7 :
    m9t06_05ba_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_8 :
    m9t06_05ba_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_9 :
    m9t06_05ba_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_10 :
    m9t06_05ba_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_11 :
    m9t06_05ba_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_12 :
    m9t06_05ba_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_13 :
    m9t06_05ba_odBoxOk 3
      ⟨140, 141, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_14 :
    m9t06_05ba_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_15 :
    m9t06_05ba_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_16 :
    m9t06_05ba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_17 :
    m9t06_05ba_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_18 :
    m9t06_05ba_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_19 :
    m9t06_05ba_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_20 :
    m9t06_05ba_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_21 :
    m9t06_05ba_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_22 :
    m9t06_05ba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_23 :
    m9t06_05ba_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_24 :
    m9t06_05ba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_25 :
    m9t06_05ba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_26 :
    m9t06_05ba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_27 :
    m9t06_05ba_odBoxOk 3
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_28 :
    m9t06_05ba_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_29 :
    m9t06_05ba_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_30 :
    m9t06_05ba_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_31 :
    m9t06_05ba_odBoxOk 3
      ⟨587, 588, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_32 :
    m9t06_05ba_odBoxOk 3
      ⟨588, 589, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_33 :
    m9t06_05ba_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_34 :
    m9t06_05ba_odBoxOk 3
      ⟨1179, 1180, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_35 :
    m9t06_05ba_odBoxOk 3
      ⟨1180, 1181, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_36 :
    m9t06_05ba_odBoxOk 3
      ⟨1181, 1182, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_37 :
    m9t06_05ba_odBoxOk 3
      ⟨1182, 1183, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_38 :
    m9t06_05ba_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_39 :
    m9t06_05ba_odBoxOk 3
      ⟨1184, 1185, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_40 :
    m9t06_05ba_odBoxOk 3
      ⟨1185, 1186, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_41 :
    m9t06_05ba_odBoxOk 3
      ⟨1186, 1187, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_42 :
    m9t06_05ba_odBoxOk 3
      ⟨1187, 1188, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_43 :
    m9t06_05ba_odBoxOk 3
      ⟨1188, 1189, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_44 :
    m9t06_05ba_odBoxOk 3
      ⟨1189, 1190, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_45 :
    m9t06_05ba_odBoxOk 3
      ⟨1190, 1191, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_46 :
    m9t06_05ba_odBoxOk 3
      ⟨1191, 1192, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_47 :
    m9t06_05ba_odBoxOk 3
      ⟨596, 597, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_48 :
    m9t06_05ba_odBoxOk 3
      ⟨597, 598, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_49 :
    m9t06_05ba_odBoxOk 3
      ⟨598, 599, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_50 :
    m9t06_05ba_odBoxOk 3
      ⟨599, 600, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_51 :
    m9t06_05ba_odBoxOk 3
      ⟨600, 601, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_52 :
    m9t06_05ba_odBoxOk 3
      ⟨601, 602, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_53 :
    m9t06_05ba_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_54 :
    m9t06_05ba_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_55 :
    m9t06_05ba_odBoxOk 3
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_56 :
    m9t06_05ba_odBoxOk 3
      ⟨605, 606, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_57 :
    m9t06_05ba_odBoxOk 3
      ⟨606, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_58 :
    m9t06_05ba_odBoxOk 3
      ⟨607, 608, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_59 :
    m9t06_05ba_odBoxOk 3
      ⟨608, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_60 :
    m9t06_05ba_odBoxOk 3
      ⟨609, 610, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_61 :
    m9t06_05ba_odBoxOk 3
      ⟨610, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_62 :
    m9t06_05ba_odBoxOk 3
      ⟨611, 613, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_63 :
    m9t06_05ba_odBoxOk 3
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_64 :
    m9t06_05ba_odBoxOk 3
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_65 :
    m9t06_05ba_odBoxOk 3
      ⟨617, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_66 :
    m9t06_05ba_odBoxOk 3
      ⟨619, 621, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_67 :
    m9t06_05ba_odBoxOk 3
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_68 :
    m9t06_05ba_odBoxOk 3
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_69 :
    m9t06_05ba_odBoxOk 3
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_70 :
    m9t06_05ba_odBoxOk 3
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_71 :
    m9t06_05ba_odBoxOk 3
      ⟨629, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_72 :
    m9t06_05ba_odBoxOk 3
      ⟨631, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_73 :
    m9t06_05ba_odBoxOk 3
      ⟨633, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_74 :
    m9t06_05ba_odBoxOk 3
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_75 :
    m9t06_05ba_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_76 :
    m9t06_05ba_odBoxOk 3
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_77 :
    m9t06_05ba_odBoxOk 3
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_78 :
    m9t06_05ba_odBoxOk 3
      ⟨643, 647, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_79 :
    m9t06_05ba_odBoxOk 3
      ⟨647, 651, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_80 :
    m9t06_05ba_odBoxOk 3
      ⟨651, 655, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_81 :
    m9t06_05ba_odBoxOk 3
      ⟨655, 659, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_82 :
    m9t06_05ba_odBoxOk 3
      ⟨659, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_83 :
    m9t06_05ba_odBoxOk 3
      ⟨663, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_84 :
    m9t06_05ba_odBoxOk 3
      ⟨667, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_85 :
    m9t06_05ba_odBoxOk 3
      ⟨671, 675, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_86 :
    m9t06_05ba_odBoxOk 3
      ⟨675, 679, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_87 :
    m9t06_05ba_odBoxOk 3
      ⟨679, 683, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_88 :
    m9t06_05ba_odBoxOk 3
      ⟨683, 687, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_89 :
    m9t06_05ba_odBoxOk 3
      ⟨687, 691, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_90 :
    m9t06_05ba_odBoxOk 3
      ⟨691, 695, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_91 :
    m9t06_05ba_odBoxOk 3
      ⟨695, 699, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_92 :
    m9t06_05ba_odBoxOk 3
      ⟨699, 703, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_93 :
    m9t06_05ba_odBoxOk 3
      ⟨703, 707, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_94 :
    m9t06_05ba_odBoxOk 3
      ⟨707, 711, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_95 :
    m9t06_05ba_odBoxOk 3
      ⟨711, 715, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_96 :
    m9t06_05ba_odBoxOk 3
      ⟨715, 719, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_97 :
    m9t06_05ba_odBoxOk 3
      ⟨719, 723, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_98 :
    m9t06_05ba_odBoxOk 3
      ⟨723, 727, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_99 :
    m9t06_05ba_odBoxOk 3
      ⟨727, 731, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_100 :
    m9t06_05ba_odBoxOk 3
      ⟨731, 735, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_101 :
    m9t06_05ba_odBoxOk 3
      ⟨735, 739, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_102 :
    m9t06_05ba_odBoxOk 3
      ⟨739, 743, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_103 :
    m9t06_05ba_odBoxOk 3
      ⟨743, 747, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_104 :
    m9t06_05ba_odBoxOk 3
      ⟨747, 751, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_105 :
    m9t06_05ba_odBoxOk 3
      ⟨751, 755, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_106 :
    m9t06_05ba_odBoxOk 3
      ⟨755, 759, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_107 :
    m9t06_05ba_odBoxOk 3
      ⟨759, 763, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_108 :
    m9t06_05ba_odBoxOk 3
      ⟨763, 767, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_109 :
    m9t06_05ba_odBoxOk 3
      ⟨767, 771, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_110 :
    m9t06_05ba_odBoxOk 3
      ⟨771, 775, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_111 :
    m9t06_05ba_odBoxOk 3
      ⟨775, 779, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_112 :
    m9t06_05ba_odBoxOk 3
      ⟨779, 783, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_113 :
    m9t06_05ba_odBoxOk 3
      ⟨783, 787, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_114 :
    m9t06_05ba_odBoxOk 3
      ⟨787, 791, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_115 :
    m9t06_05ba_odBoxOk 3
      ⟨791, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_116 :
    m9t06_05ba_odBoxOk 3
      ⟨795, 799, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_117 :
    m9t06_05ba_odBoxOk 3
      ⟨799, 803, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_118 :
    m9t06_05ba_odBoxOk 3
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_119 :
    m9t06_05ba_odBoxOk 3
      ⟨807, 811, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_120 :
    m9t06_05ba_odBoxOk 3
      ⟨811, 815, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_121 :
    m9t06_05ba_odBoxOk 3
      ⟨815, 819, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_122 :
    m9t06_05ba_odBoxOk 3
      ⟨819, 823, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_123 :
    m9t06_05ba_odBoxOk 3
      ⟨823, 827, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_124 :
    m9t06_05ba_odBoxOk 3
      ⟨827, 831, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_125 :
    m9t06_05ba_odBoxOk 3
      ⟨831, 835, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_126 :
    m9t06_05ba_odBoxOk 3
      ⟨835, 839, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_127 :
    m9t06_05ba_odBoxOk 3
      ⟨839, 843, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_128 :
    m9t06_05ba_odBoxOk 3
      ⟨843, 847, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_129 :
    m9t06_05ba_odBoxOk 3
      ⟨847, 851, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_130 :
    m9t06_05ba_odBoxOk 3
      ⟨851, 855, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_131 :
    m9t06_05ba_odBoxOk 3
      ⟨855, 859, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_132 :
    m9t06_05ba_odBoxOk 3
      ⟨859, 863, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_133 :
    m9t06_05ba_odBoxOk 3
      ⟨863, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_134 :
    m9t06_05ba_odBoxOk 3
      ⟨867, 871, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_135 :
    m9t06_05ba_odBoxOk 3
      ⟨871, 875, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_136 :
    m9t06_05ba_odBoxOk 3
      ⟨875, 879, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_137 :
    m9t06_05ba_odBoxOk 3
      ⟨879, 883, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_138 :
    m9t06_05ba_odBoxOk 3
      ⟨883, 887, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_139 :
    m9t06_05ba_odBoxOk 3
      ⟨887, 891, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_140 :
    m9t06_05ba_odBoxOk 3
      ⟨891, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_141 :
    m9t06_05ba_odBoxOk 3
      ⟨895, 899, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_142 :
    m9t06_05ba_odBoxOk 3
      ⟨899, 903, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_143 :
    m9t06_05ba_odBoxOk 3
      ⟨903, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_144 :
    m9t06_05ba_odBoxOk 3
      ⟨907, 911, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_145 :
    m9t06_05ba_odBoxOk 3
      ⟨911, 915, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_146 :
    m9t06_05ba_odBoxOk 3
      ⟨915, 919, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_147 :
    m9t06_05ba_odBoxOk 3
      ⟨919, 923, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_148 :
    m9t06_05ba_odBoxOk 3
      ⟨923, 927, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_149 :
    m9t06_05ba_odBoxOk 3
      ⟨927, 931, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_150 :
    m9t06_05ba_odBoxOk 3
      ⟨931, 935, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_151 :
    m9t06_05ba_odBoxOk 3
      ⟨935, 939, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_152 :
    m9t06_05ba_odBoxOk 3
      ⟨939, 943, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_153 :
    m9t06_05ba_odBoxOk 3
      ⟨943, 947, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_154 :
    m9t06_05ba_odBoxOk 3
      ⟨947, 951, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_155 :
    m9t06_05ba_odBoxOk 3
      ⟨951, 955, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_156 :
    m9t06_05ba_odBoxOk 3
      ⟨955, 959, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_157 :
    m9t06_05ba_odBoxOk 3
      ⟨959, 963, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_158 :
    m9t06_05ba_odBoxOk 3
      ⟨963, 967, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_159 :
    m9t06_05ba_odBoxOk 3
      ⟨967, 971, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_160 :
    m9t06_05ba_odBoxOk 3
      ⟨971, 975, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_161 :
    m9t06_05ba_odBoxOk 3
      ⟨975, 979, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_162 :
    m9t06_05ba_odBoxOk 3
      ⟨979, 983, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_163 :
    m9t06_05ba_odBoxOk 3
      ⟨983, 987, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_164 :
    m9t06_05ba_odBoxOk 3
      ⟨987, 991, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_165 :
    m9t06_05ba_odBoxOk 3
      ⟨991, 995, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_166 :
    m9t06_05ba_odBoxOk 3
      ⟨995, 999, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_167 :
    m9t06_05ba_odBoxOk 3
      ⟨999, 1003, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_168 :
    m9t06_05ba_odBoxOk 3
      ⟨1003, 1007, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_169 :
    m9t06_05ba_odBoxOk 3
      ⟨1007, 1011, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_170 :
    m9t06_05ba_odBoxOk 3
      ⟨1011, 1015, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_171 :
    m9t06_05ba_odBoxOk 3
      ⟨1015, 1019, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_172 :
    m9t06_05ba_odBoxOk 3
      ⟨1019, 1023, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_173 :
    m9t06_05ba_odBoxOk 3
      ⟨1023, 1027, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_174 :
    m9t06_05ba_odBoxOk 3
      ⟨1027, 1031, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_175 :
    m9t06_05ba_odBoxOk 3
      ⟨1031, 1035, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_176 :
    m9t06_05ba_odBoxOk 3
      ⟨1035, 1039, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_177 :
    m9t06_05ba_odBoxOk 3
      ⟨1039, 1043, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_178 :
    m9t06_05ba_odBoxOk 3
      ⟨1043, 1047, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_179 :
    m9t06_05ba_odBoxOk 3
      ⟨1047, 1051, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_180 :
    m9t06_05ba_odBoxOk 3
      ⟨1051, 1055, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_181 :
    m9t06_05ba_odBoxOk 3
      ⟨1055, 1059, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_182 :
    m9t06_05ba_odBoxOk 3
      ⟨1059, 1063, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_183 :
    m9t06_05ba_odBoxOk 3
      ⟨1063, 1067, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_184 :
    m9t06_05ba_odBoxOk 3
      ⟨1067, 1071, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_185 :
    m9t06_05ba_odBoxOk 3
      ⟨1071, 1075, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_186 :
    m9t06_05ba_odBoxOk 3
      ⟨1075, 1079, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_187 :
    m9t06_05ba_odBoxOk 3
      ⟨1079, 1083, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_188 :
    m9t06_05ba_odBoxOk 3
      ⟨1083, 1087, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_189 :
    m9t06_05ba_odBoxOk 3
      ⟨1087, 1091, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_190 :
    m9t06_05ba_odBoxOk 3
      ⟨1091, 1095, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_191 :
    m9t06_05ba_odBoxOk 3
      ⟨1095, 1099, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_192 :
    m9t06_05ba_odBoxOk 3
      ⟨1099, 1103, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_193 :
    m9t06_05ba_odBoxOk 3
      ⟨1103, 1107, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_194 :
    m9t06_05ba_odBoxOk 3
      ⟨1107, 1111, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_195 :
    m9t06_05ba_odBoxOk 3
      ⟨1111, 1115, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_196 :
    m9t06_05ba_odBoxOk 3
      ⟨1115, 1119, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_197 :
    m9t06_05ba_odBoxOk 3
      ⟨1119, 1123, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_198 :
    m9t06_05ba_odBoxOk 3
      ⟨1123, 1127, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_199 :
    m9t06_05ba_odBoxOk 3
      ⟨1127, 1131, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_200 :
    m9t06_05ba_odBoxOk 3
      ⟨1131, 1135, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_201 :
    m9t06_05ba_odBoxOk 3
      ⟨1135, 1139, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_202 :
    m9t06_05ba_odBoxOk 3
      ⟨1139, 1143, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_203 :
    m9t06_05ba_odBoxOk 3
      ⟨1143, 1147, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_204 :
    m9t06_05ba_odBoxOk 3
      ⟨1147, 1151, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_205 :
    m9t06_05ba_odBoxOk 3
      ⟨1151, 1155, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_206 :
    m9t06_05ba_odBoxOk 3
      ⟨1155, 1159, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_207 :
    m9t06_05ba_odBoxOk 3
      ⟨1159, 1163, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_208 :
    m9t06_05ba_odBoxOk 3
      ⟨1163, 1171, 128, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_209 :
    m9t06_05ba_odBoxOk 3
      ⟨1171, 1179, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_210 :
    m9t06_05ba_odBoxOk 3
      ⟨1179, 1187, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_211 :
    m9t06_05ba_odBoxOk 3
      ⟨1187, 1195, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_212 :
    m9t06_05ba_odBoxOk 3
      ⟨1195, 1203, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_213 :
    m9t06_05ba_odBoxOk 3
      ⟨1203, 1211, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_214 :
    m9t06_05ba_odBoxOk 3
      ⟨1211, 1219, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_215 :
    m9t06_05ba_odBoxOk 3
      ⟨1219, 1227, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_216 :
    m9t06_05ba_odBoxOk 3
      ⟨1227, 1235, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_217 :
    m9t06_05ba_odBoxOk 3
      ⟨1235, 1243, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_218 :
    m9t06_05ba_odBoxOk 3
      ⟨1243, 1251, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_219 :
    m9t06_05ba_odBoxOk 3
      ⟨1251, 1259, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_220 :
    m9t06_05ba_odBoxOk 3
      ⟨1259, 1267, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_221 :
    m9t06_05ba_odBoxOk 3
      ⟨1267, 1275, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_222 :
    m9t06_05ba_odBoxOk 3
      ⟨1275, 1283, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_223 :
    m9t06_05ba_odBoxOk 3
      ⟨1283, 1291, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_224 :
    m9t06_05ba_odBoxOk 3
      ⟨1291, 1299, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_225 :
    m9t06_05ba_odBoxOk 3
      ⟨1299, 1307, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_226 :
    m9t06_05ba_odBoxOk 3
      ⟨1307, 1315, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_227 :
    m9t06_05ba_odBoxOk 3
      ⟨1315, 1323, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_228 :
    m9t06_05ba_odBoxOk 3
      ⟨1323, 1339, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_229 :
    m9t06_05ba_odBoxOk 3
      ⟨1339, 1355, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_230 :
    m9t06_05ba_odBoxOk 3
      ⟨1355, 1371, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_231 :
    m9t06_05ba_odBoxOk 3
      ⟨1371, 1387, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_232 :
    m9t06_05ba_odBoxOk 3
      ⟨1387, 1403, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_233 :
    m9t06_05ba_odBoxOk 3
      ⟨1403, 1419, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_234 :
    m9t06_05ba_odBoxOk 3
      ⟨1419, 1435, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_235 :
    m9t06_05ba_odBoxOk 3
      ⟨1435, 1451, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_236 :
    m9t06_05ba_odBoxOk 3
      ⟨1451, 1467, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_237 :
    m9t06_05ba_odBoxOk 3
      ⟨1467, 1483, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_238 :
    m9t06_05ba_odBoxOk 3
      ⟨1483, 1499, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_239 :
    m9t06_05ba_odBoxOk 3
      ⟨1499, 1515, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_240 :
    m9t06_05ba_odBoxOk 3
      ⟨1515, 1531, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_241 :
    m9t06_05ba_odBoxOk 3
      ⟨1531, 1547, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_242 :
    m9t06_05ba_odBoxOk 3
      ⟨1547, 1563, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_243 :
    m9t06_05ba_odBoxOk 3
      ⟨1563, 1579, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_244 :
    m9t06_05ba_odBoxOk 3
      ⟨1579, 1611, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_245 :
    m9t06_05ba_odBoxOk 3
      ⟨1611, 1643, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_246 :
    m9t06_05ba_odBoxOk 3
      ⟨1643, 1675, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_247 :
    m9t06_05ba_odBoxOk 3
      ⟨1675, 1707, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_248 :
    m9t06_05ba_odBoxOk 3
      ⟨1707, 1739, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_249 :
    m9t06_05ba_odBoxOk 3
      ⟨1739, 1771, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_250 :
    m9t06_05ba_odBoxOk 3
      ⟨1771, 1803, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_251 :
    m9t06_05ba_odBoxOk 3
      ⟨1803, 1835, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_252 :
    m9t06_05ba_odBoxOk 3
      ⟨1835, 1867, 128, 34, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_253 :
    m9t06_05ba_odBoxOk 3
      ⟨1867, 1899, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_254 :
    m9t06_05ba_odBoxOk 3
      ⟨1899, 1931, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_255 :
    m9t06_05ba_odBoxOk 3
      ⟨1931, 1963, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_256 :
    m9t06_05ba_odBoxOk 3
      ⟨1963, 1995, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_257 :
    m9t06_05ba_odBoxOk 3
      ⟨1995, 2027, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_258 :
    m9t06_05ba_odBoxOk 3
      ⟨2027, 2091, 128, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_259 :
    m9t06_05ba_odBoxOk 3
      ⟨2091, 2155, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_260 :
    m9t06_05ba_odBoxOk 3
      ⟨2155, 2219, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_261 :
    m9t06_05ba_odBoxOk 3
      ⟨2219, 2283, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_262 :
    m9t06_05ba_odBoxOk 3
      ⟨2283, 2347, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_263 :
    m9t06_05ba_odBoxOk 3
      ⟨2347, 2411, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_264 :
    m9t06_05ba_odBoxOk 3
      ⟨2411, 2475, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_265 :
    m9t06_05ba_odBoxOk 3
      ⟨2475, 2539, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_266 :
    m9t06_05ba_odBoxOk 3
      ⟨2539, 2603, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_267 :
    m9t06_05ba_odBoxOk 3
      ⟨2603, 2667, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_268 :
    m9t06_05ba_odBoxOk 3
      ⟨2667, 2731, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_269 :
    m9t06_05ba_odBoxOk 3
      ⟨2731, 2795, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_270 :
    m9t06_05ba_odBoxOk 3
      ⟨2795, 2859, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_271 :
    m9t06_05ba_odBoxOk 3
      ⟨2859, 2923, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_272 :
    m9t06_05ba_odBoxOk 3
      ⟨2923, 3051, 128, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_273 :
    m9t06_05ba_odBoxOk 3
      ⟨3051, 3179, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_274 :
    m9t06_05ba_odBoxOk 3
      ⟨3179, 3307, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_275 :
    m9t06_05ba_odBoxOk 3
      ⟨3307, 3435, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_276 :
    m9t06_05ba_odBoxOk 3
      ⟨3435, 3563, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_277 :
    m9t06_05ba_odBoxOk 3
      ⟨3563, 3691, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_278 :
    m9t06_05ba_odBoxOk 3
      ⟨3691, 3819, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_279 :
    m9t06_05ba_odBoxOk 3
      ⟨3819, 3947, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_280 :
    m9t06_05ba_odBoxOk 3
      ⟨3947, 4075, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_281 :
    m9t06_05ba_odBoxOk 3
      ⟨4075, 4203, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_282 :
    m9t06_05ba_odBoxOk 3
      ⟨4203, 4331, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_283 :
    m9t06_05ba_odBoxOk 3
      ⟨4331, 4459, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_284 :
    m9t06_05ba_odBoxOk 3
      ⟨4459, 4587, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_285 :
    m9t06_05ba_odBoxOk 3
      ⟨4587, 4843, 128, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_286 :
    m9t06_05ba_odBoxOk 3
      ⟨4843, 5099, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_287 :
    m9t06_05ba_odBoxOk 3
      ⟨5099, 5355, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_288 :
    m9t06_05ba_odBoxOk 3
      ⟨5355, 5611, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_289 :
    m9t06_05ba_odBoxOk 3
      ⟨5611, 5867, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_290 :
    m9t06_05ba_odBoxOk 3
      ⟨5867, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_05ba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05ba_pPos m9t06_05ba_pNeg m9t06_05ba_pPosCol m9t06_05ba_pNegCol
      2066 2067 5578 5580 4000 3
      48 1
      609 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05ba_pPos m9t06_05ba_pNeg m9t06_05ba_pPosCol m9t06_05ba_pNegCol
      2066 2067 5578 5580 4000 3
      48 1
      4 1 (m9t06_05ba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_59 <|
  hr
private theorem m9t06_05ba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05ba_pPos m9t06_05ba_pNeg m9t06_05ba_pPosCol m9t06_05ba_pNegCol
      2066 2067 5578 5580 4000 3
      48 1
      811 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05ba_pPos m9t06_05ba_pNeg m9t06_05ba_pPosCol m9t06_05ba_pNegCol
      2066 2067 5578 5580 4000 3
      48 1
      609 128 (m9t06_05ba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_119 <|
  hr
private theorem m9t06_05ba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05ba_pPos m9t06_05ba_pNeg m9t06_05ba_pPosCol m9t06_05ba_pNegCol
      2066 2067 5578 5580 4000 3
      48 1
      1051 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05ba_pPos m9t06_05ba_pNeg m9t06_05ba_pPosCol m9t06_05ba_pNegCol
      2066 2067 5578 5580 4000 3
      48 1
      811 128 (m9t06_05ba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_179 <|
  hr
private theorem m9t06_05ba_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05ba_pPos m9t06_05ba_pNeg m9t06_05ba_pPosCol m9t06_05ba_pNegCol
      2066 2067 5578 5580 4000 3
      48 1
      1515 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05ba_pPos m9t06_05ba_pNeg m9t06_05ba_pPosCol m9t06_05ba_pNegCol
      2066 2067 5578 5580 4000 3
      48 1
      1051 128 (m9t06_05ba_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_239 <|
  hr
private theorem m9t06_05ba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05ba_pPos m9t06_05ba_pNeg m9t06_05ba_pPosCol m9t06_05ba_pNegCol
      2066 2067 5578 5580 4000 3
      48 1
      1515 128 m9t06_05ba_od3_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_05ba_od3_290 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06_05ba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_05ba_pPos m9t06_05ba_pNeg m9t06_05ba_pPosCol m9t06_05ba_pNegCol
      2066 2067 5578 5580 4000 3
      48 1
      4 1 m9t06_05ba_od3_boxes = true :=
  m9t06_05ba_od3_ok_s0 <|
  m9t06_05ba_od3_ok_s1 <|
  m9t06_05ba_od3_ok_s2 <|
  m9t06_05ba_od3_ok_s3 <|
  m9t06_05ba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
