/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC08bCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.517]x[1.378,1.3785]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9sc_08b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_08b_od3_0 :
    m9sc_08b_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_1 :
    m9sc_08b_odBoxOk 3
      ⟨257, 259, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_2 :
    m9sc_08b_odBoxOk 3
      ⟨259, 261, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_3 :
    m9sc_08b_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_4 :
    m9sc_08b_odBoxOk 3
      ⟨263, 265, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_5 :
    m9sc_08b_odBoxOk 3
      ⟨265, 267, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_6 :
    m9sc_08b_odBoxOk 3
      ⟨267, 269, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_7 :
    m9sc_08b_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_8 :
    m9sc_08b_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_9 :
    m9sc_08b_odBoxOk 3
      ⟨273, 275, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_10 :
    m9sc_08b_odBoxOk 3
      ⟨275, 277, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_11 :
    m9sc_08b_odBoxOk 3
      ⟨277, 278, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_12 :
    m9sc_08b_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_13 :
    m9sc_08b_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_14 :
    m9sc_08b_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_15 :
    m9sc_08b_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_16 :
    m9sc_08b_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_17 :
    m9sc_08b_odBoxOk 3
      ⟨283, 284, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_18 :
    m9sc_08b_odBoxOk 3
      ⟨284, 285, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_19 :
    m9sc_08b_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_20 :
    m9sc_08b_odBoxOk 3
      ⟨286, 287, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_21 :
    m9sc_08b_odBoxOk 3
      ⟨287, 288, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_22 :
    m9sc_08b_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_23 :
    m9sc_08b_odBoxOk 3
      ⟨577, 578, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_24 :
    m9sc_08b_odBoxOk 3
      ⟨578, 579, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_25 :
    m9sc_08b_odBoxOk 3
      ⟨579, 580, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_26 :
    m9sc_08b_odBoxOk 3
      ⟨580, 581, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_27 :
    m9sc_08b_odBoxOk 3
      ⟨581, 582, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_28 :
    m9sc_08b_odBoxOk 3
      ⟨1164, 1165, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_29 :
    m9sc_08b_odBoxOk 3
      ⟨1165, 1166, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_30 :
    m9sc_08b_odBoxOk 3
      ⟨1166, 1167, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_31 :
    m9sc_08b_odBoxOk 3
      ⟨1167, 1168, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_32 :
    m9sc_08b_odBoxOk 3
      ⟨1168, 1169, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_33 :
    m9sc_08b_odBoxOk 3
      ⟨1169, 1170, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_34 :
    m9sc_08b_odBoxOk 3
      ⟨1170, 1171, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_35 :
    m9sc_08b_odBoxOk 3
      ⟨1171, 1172, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_36 :
    m9sc_08b_odBoxOk 3
      ⟨1172, 1173, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_37 :
    m9sc_08b_odBoxOk 3
      ⟨1173, 1174, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_38 :
    m9sc_08b_odBoxOk 3
      ⟨1174, 1175, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_39 :
    m9sc_08b_odBoxOk 3
      ⟨1175, 1176, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_40 :
    m9sc_08b_odBoxOk 3
      ⟨1176, 1177, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_41 :
    m9sc_08b_odBoxOk 3
      ⟨1177, 1178, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_42 :
    m9sc_08b_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_43 :
    m9sc_08b_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_44 :
    m9sc_08b_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_45 :
    m9sc_08b_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_46 :
    m9sc_08b_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_47 :
    m9sc_08b_odBoxOk 3
      ⟨1183, 1184, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_48 :
    m9sc_08b_odBoxOk 3
      ⟨1184, 1185, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_49 :
    m9sc_08b_odBoxOk 3
      ⟨1185, 1186, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_50 :
    m9sc_08b_odBoxOk 3
      ⟨593, 594, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_51 :
    m9sc_08b_odBoxOk 3
      ⟨594, 595, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_52 :
    m9sc_08b_odBoxOk 3
      ⟨595, 596, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_53 :
    m9sc_08b_odBoxOk 3
      ⟨596, 597, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_54 :
    m9sc_08b_odBoxOk 3
      ⟨597, 598, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_55 :
    m9sc_08b_odBoxOk 3
      ⟨598, 599, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_56 :
    m9sc_08b_odBoxOk 3
      ⟨599, 600, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_57 :
    m9sc_08b_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_58 :
    m9sc_08b_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_59 :
    m9sc_08b_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_60 :
    m9sc_08b_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_61 :
    m9sc_08b_odBoxOk 3
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_62 :
    m9sc_08b_odBoxOk 3
      ⟨605, 606, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_63 :
    m9sc_08b_odBoxOk 3
      ⟨606, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_64 :
    m9sc_08b_odBoxOk 3
      ⟨607, 608, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_65 :
    m9sc_08b_odBoxOk 3
      ⟨608, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_66 :
    m9sc_08b_odBoxOk 3
      ⟨609, 610, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_67 :
    m9sc_08b_odBoxOk 3
      ⟨610, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_68 :
    m9sc_08b_odBoxOk 3
      ⟨611, 612, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_69 :
    m9sc_08b_odBoxOk 3
      ⟨612, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_70 :
    m9sc_08b_odBoxOk 3
      ⟨613, 614, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_71 :
    m9sc_08b_odBoxOk 3
      ⟨614, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_72 :
    m9sc_08b_odBoxOk 3
      ⟨615, 617, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_73 :
    m9sc_08b_odBoxOk 3
      ⟨617, 619, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_74 :
    m9sc_08b_odBoxOk 3
      ⟨619, 621, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_75 :
    m9sc_08b_odBoxOk 3
      ⟨621, 623, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_76 :
    m9sc_08b_odBoxOk 3
      ⟨623, 625, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_77 :
    m9sc_08b_odBoxOk 3
      ⟨625, 627, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_78 :
    m9sc_08b_odBoxOk 3
      ⟨627, 629, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_79 :
    m9sc_08b_odBoxOk 3
      ⟨629, 631, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_80 :
    m9sc_08b_odBoxOk 3
      ⟨631, 633, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_81 :
    m9sc_08b_odBoxOk 3
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_82 :
    m9sc_08b_odBoxOk 3
      ⟨635, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_83 :
    m9sc_08b_odBoxOk 3
      ⟨637, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_84 :
    m9sc_08b_odBoxOk 3
      ⟨639, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_85 :
    m9sc_08b_odBoxOk 3
      ⟨641, 643, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_86 :
    m9sc_08b_odBoxOk 3
      ⟨643, 645, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_87 :
    m9sc_08b_odBoxOk 3
      ⟨645, 647, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_88 :
    m9sc_08b_odBoxOk 3
      ⟨647, 649, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_89 :
    m9sc_08b_odBoxOk 3
      ⟨649, 651, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_90 :
    m9sc_08b_odBoxOk 3
      ⟨651, 653, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_91 :
    m9sc_08b_odBoxOk 3
      ⟨653, 655, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_92 :
    m9sc_08b_odBoxOk 3
      ⟨655, 657, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_93 :
    m9sc_08b_odBoxOk 3
      ⟨657, 659, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_94 :
    m9sc_08b_odBoxOk 3
      ⟨659, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_95 :
    m9sc_08b_odBoxOk 3
      ⟨661, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_96 :
    m9sc_08b_odBoxOk 3
      ⟨663, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_97 :
    m9sc_08b_odBoxOk 3
      ⟨665, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_98 :
    m9sc_08b_odBoxOk 3
      ⟨667, 669, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_99 :
    m9sc_08b_odBoxOk 3
      ⟨669, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_100 :
    m9sc_08b_odBoxOk 3
      ⟨671, 673, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_101 :
    m9sc_08b_odBoxOk 3
      ⟨673, 675, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_102 :
    m9sc_08b_odBoxOk 3
      ⟨675, 677, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_103 :
    m9sc_08b_odBoxOk 3
      ⟨677, 679, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_104 :
    m9sc_08b_odBoxOk 3
      ⟨679, 681, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_105 :
    m9sc_08b_odBoxOk 3
      ⟨681, 685, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_106 :
    m9sc_08b_odBoxOk 3
      ⟨685, 689, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_107 :
    m9sc_08b_odBoxOk 3
      ⟨689, 693, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_108 :
    m9sc_08b_odBoxOk 3
      ⟨693, 697, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_109 :
    m9sc_08b_odBoxOk 3
      ⟨697, 701, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_110 :
    m9sc_08b_odBoxOk 3
      ⟨701, 705, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_111 :
    m9sc_08b_odBoxOk 3
      ⟨705, 709, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_112 :
    m9sc_08b_odBoxOk 3
      ⟨709, 713, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_113 :
    m9sc_08b_odBoxOk 3
      ⟨713, 717, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_114 :
    m9sc_08b_odBoxOk 3
      ⟨717, 721, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_115 :
    m9sc_08b_odBoxOk 3
      ⟨721, 725, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_116 :
    m9sc_08b_odBoxOk 3
      ⟨725, 729, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_117 :
    m9sc_08b_odBoxOk 3
      ⟨729, 733, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_118 :
    m9sc_08b_odBoxOk 3
      ⟨733, 737, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_119 :
    m9sc_08b_odBoxOk 3
      ⟨737, 745, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_120 :
    m9sc_08b_odBoxOk 3
      ⟨745, 753, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_121 :
    m9sc_08b_odBoxOk 3
      ⟨753, 761, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_122 :
    m9sc_08b_odBoxOk 3
      ⟨761, 769, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_123 :
    m9sc_08b_odBoxOk 3
      ⟨769, 777, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_124 :
    m9sc_08b_odBoxOk 3
      ⟨777, 785, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_125 :
    m9sc_08b_odBoxOk 3
      ⟨785, 793, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_126 :
    m9sc_08b_odBoxOk 3
      ⟨793, 801, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_127 :
    m9sc_08b_odBoxOk 3
      ⟨801, 809, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_128 :
    m9sc_08b_odBoxOk 3
      ⟨809, 817, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_129 :
    m9sc_08b_odBoxOk 3
      ⟨817, 825, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_130 :
    m9sc_08b_odBoxOk 3
      ⟨825, 833, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_131 :
    m9sc_08b_odBoxOk 3
      ⟨833, 849, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_132 :
    m9sc_08b_odBoxOk 3
      ⟨849, 865, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_133 :
    m9sc_08b_odBoxOk 3
      ⟨865, 881, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_134 :
    m9sc_08b_odBoxOk 3
      ⟨881, 897, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_135 :
    m9sc_08b_odBoxOk 3
      ⟨897, 913, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_136 :
    m9sc_08b_odBoxOk 3
      ⟨913, 929, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_137 :
    m9sc_08b_odBoxOk 3
      ⟨929, 945, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_138 :
    m9sc_08b_odBoxOk 3
      ⟨945, 961, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_139 :
    m9sc_08b_odBoxOk 3
      ⟨961, 977, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_140 :
    m9sc_08b_odBoxOk 3
      ⟨977, 993, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_141 :
    m9sc_08b_odBoxOk 3
      ⟨993, 1009, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_142 :
    m9sc_08b_odBoxOk 3
      ⟨1009, 1025, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_143 :
    m9sc_08b_odBoxOk 3
      ⟨1025, 1041, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_144 :
    m9sc_08b_odBoxOk 3
      ⟨1041, 1057, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_145 :
    m9sc_08b_odBoxOk 3
      ⟨1057, 1073, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_146 :
    m9sc_08b_odBoxOk 3
      ⟨1073, 1089, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_147 :
    m9sc_08b_odBoxOk 3
      ⟨1089, 1105, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_148 :
    m9sc_08b_odBoxOk 3
      ⟨1105, 1121, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_149 :
    m9sc_08b_odBoxOk 3
      ⟨1121, 1137, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_150 :
    m9sc_08b_odBoxOk 3
      ⟨1137, 1169, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_151 :
    m9sc_08b_odBoxOk 3
      ⟨1169, 1201, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_152 :
    m9sc_08b_odBoxOk 3
      ⟨1201, 1233, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_153 :
    m9sc_08b_odBoxOk 3
      ⟨1233, 1265, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_154 :
    m9sc_08b_odBoxOk 3
      ⟨1265, 1297, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_155 :
    m9sc_08b_odBoxOk 3
      ⟨1297, 1329, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_156 :
    m9sc_08b_odBoxOk 3
      ⟨1329, 1361, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_157 :
    m9sc_08b_odBoxOk 3
      ⟨1361, 1393, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_158 :
    m9sc_08b_odBoxOk 3
      ⟨1393, 1425, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_159 :
    m9sc_08b_odBoxOk 3
      ⟨1425, 1457, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_160 :
    m9sc_08b_odBoxOk 3
      ⟨1457, 1489, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_161 :
    m9sc_08b_odBoxOk 3
      ⟨1489, 1521, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_162 :
    m9sc_08b_odBoxOk 3
      ⟨1521, 1553, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_163 :
    m9sc_08b_odBoxOk 3
      ⟨1553, 1585, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_164 :
    m9sc_08b_odBoxOk 3
      ⟨1585, 1617, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_165 :
    m9sc_08b_odBoxOk 3
      ⟨1617, 1649, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_166 :
    m9sc_08b_odBoxOk 3
      ⟨1649, 1681, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_167 :
    m9sc_08b_odBoxOk 3
      ⟨1681, 1713, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_168 :
    m9sc_08b_odBoxOk 3
      ⟨1713, 1745, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_169 :
    m9sc_08b_odBoxOk 3
      ⟨1745, 1777, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_170 :
    m9sc_08b_odBoxOk 3
      ⟨1777, 1809, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_171 :
    m9sc_08b_odBoxOk 3
      ⟨1809, 1841, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_172 :
    m9sc_08b_odBoxOk 3
      ⟨1841, 1873, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_173 :
    m9sc_08b_odBoxOk 3
      ⟨1873, 1905, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_174 :
    m9sc_08b_odBoxOk 3
      ⟨1905, 1937, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_175 :
    m9sc_08b_odBoxOk 3
      ⟨1937, 1969, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_176 :
    m9sc_08b_odBoxOk 3
      ⟨1969, 2001, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_177 :
    m9sc_08b_odBoxOk 3
      ⟨2001, 2033, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_178 :
    m9sc_08b_odBoxOk 3
      ⟨2033, 2097, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_179 :
    m9sc_08b_odBoxOk 3
      ⟨2097, 2161, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_180 :
    m9sc_08b_odBoxOk 3
      ⟨2161, 2225, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_181 :
    m9sc_08b_odBoxOk 3
      ⟨2225, 2289, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_182 :
    m9sc_08b_odBoxOk 3
      ⟨2289, 2353, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_183 :
    m9sc_08b_odBoxOk 3
      ⟨2353, 2417, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_184 :
    m9sc_08b_odBoxOk 3
      ⟨2417, 2481, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_185 :
    m9sc_08b_odBoxOk 3
      ⟨2481, 2545, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_186 :
    m9sc_08b_odBoxOk 3
      ⟨2545, 2609, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_187 :
    m9sc_08b_odBoxOk 3
      ⟨2609, 2673, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_188 :
    m9sc_08b_odBoxOk 3
      ⟨2673, 2737, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_189 :
    m9sc_08b_odBoxOk 3
      ⟨2737, 2801, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_190 :
    m9sc_08b_odBoxOk 3
      ⟨2801, 2865, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_191 :
    m9sc_08b_odBoxOk 3
      ⟨2865, 2929, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_192 :
    m9sc_08b_odBoxOk 3
      ⟨2929, 3057, 128, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_193 :
    m9sc_08b_odBoxOk 3
      ⟨3057, 3185, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_194 :
    m9sc_08b_odBoxOk 3
      ⟨3185, 3313, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_195 :
    m9sc_08b_odBoxOk 3
      ⟨3313, 3441, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_196 :
    m9sc_08b_odBoxOk 3
      ⟨3441, 3569, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_197 :
    m9sc_08b_odBoxOk 3
      ⟨3569, 3697, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_198 :
    m9sc_08b_odBoxOk 3
      ⟨3697, 3825, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_199 :
    m9sc_08b_odBoxOk 3
      ⟨3825, 3953, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_200 :
    m9sc_08b_odBoxOk 3
      ⟨3953, 4081, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_201 :
    m9sc_08b_odBoxOk 3
      ⟨4081, 4209, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_202 :
    m9sc_08b_odBoxOk 3
      ⟨4209, 4337, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_203 :
    m9sc_08b_odBoxOk 3
      ⟨4337, 4465, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_204 :
    m9sc_08b_odBoxOk 3
      ⟨4465, 4721, 128, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_205 :
    m9sc_08b_odBoxOk 3
      ⟨4721, 4977, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_206 :
    m9sc_08b_odBoxOk 3
      ⟨4977, 5233, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_207 :
    m9sc_08b_odBoxOk 3
      ⟨5233, 5489, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_208 :
    m9sc_08b_odBoxOk 3
      ⟨5489, 5745, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_209 :
    m9sc_08b_odBoxOk 3
      ⟨11490, 11889, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_210 :
    m9sc_08b_odBoxOk 3
      ⟨11889, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_08b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 3
      48 1
      603 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 3
      48 1
      4 1 (m9sc_08b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_59 <|
  hr
private theorem m9sc_08b_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 3
      48 1
      745 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 3
      48 1
      603 128 (m9sc_08b_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_119 <|
  hr
private theorem m9sc_08b_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 3
      48 1
      2161 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 3
      48 1
      745 128 (m9sc_08b_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_179 <|
  hr
private theorem m9sc_08b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 3
      48 1
      2161 128 m9sc_08b_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_08b_od3_210 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sc_08b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_08b_pPos m9sc_08b_pNeg m9sc_08b_pPosCol m9sc_08b_pNegCol
      1033 1034 2756 2757 2000 3
      48 1
      4 1 m9sc_08b_od3_boxes = true :=
  m9sc_08b_od3_ok_s0 <|
  m9sc_08b_od3_ok_s1 <|
  m9sc_08b_od3_ok_s2 <|
  m9sc_08b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
