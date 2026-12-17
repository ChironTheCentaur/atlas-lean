/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0507bCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.517]x[1.3935,1.394]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t05_07b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_07b_od3_0 :
    m9t05_07b_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_1 :
    m9t05_07b_odBoxOk 3
      ⟨257, 259, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_2 :
    m9t05_07b_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_3 :
    m9t05_07b_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_4 :
    m9t05_07b_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_5 :
    m9t05_07b_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_6 :
    m9t05_07b_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_7 :
    m9t05_07b_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_8 :
    m9t05_07b_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_9 :
    m9t05_07b_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_10 :
    m9t05_07b_odBoxOk 3
      ⟨275, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_11 :
    m9t05_07b_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_12 :
    m9t05_07b_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_13 :
    m9t05_07b_odBoxOk 3
      ⟨281, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_14 :
    m9t05_07b_odBoxOk 3
      ⟨283, 285, 64, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_15 :
    m9t05_07b_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_16 :
    m9t05_07b_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_17 :
    m9t05_07b_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_18 :
    m9t05_07b_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_19 :
    m9t05_07b_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_20 :
    m9t05_07b_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_21 :
    m9t05_07b_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_22 :
    m9t05_07b_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_23 :
    m9t05_07b_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_24 :
    m9t05_07b_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_25 :
    m9t05_07b_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_26 :
    m9t05_07b_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_27 :
    m9t05_07b_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_28 :
    m9t05_07b_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_29 :
    m9t05_07b_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_30 :
    m9t05_07b_odBoxOk 3
      ⟨1175, 1176, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_31 :
    m9t05_07b_odBoxOk 3
      ⟨1176, 1177, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_32 :
    m9t05_07b_odBoxOk 3
      ⟨1177, 1178, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_33 :
    m9t05_07b_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_34 :
    m9t05_07b_odBoxOk 3
      ⟨1179, 1180, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_35 :
    m9t05_07b_odBoxOk 3
      ⟨1180, 1181, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_36 :
    m9t05_07b_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_37 :
    m9t05_07b_odBoxOk 3
      ⟨1182, 1183, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_38 :
    m9t05_07b_odBoxOk 3
      ⟨2366, 2367, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_39 :
    m9t05_07b_odBoxOk 3
      ⟨2367, 2368, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_40 :
    m9t05_07b_odBoxOk 3
      ⟨2368, 2369, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_41 :
    m9t05_07b_odBoxOk 3
      ⟨2369, 2370, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_42 :
    m9t05_07b_odBoxOk 3
      ⟨2370, 2371, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_43 :
    m9t05_07b_odBoxOk 3
      ⟨2371, 2372, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_44 :
    m9t05_07b_odBoxOk 3
      ⟨2372, 2373, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_45 :
    m9t05_07b_odBoxOk 3
      ⟨2373, 2374, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_46 :
    m9t05_07b_odBoxOk 3
      ⟨2374, 2375, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_47 :
    m9t05_07b_odBoxOk 3
      ⟨2375, 2376, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_48 :
    m9t05_07b_odBoxOk 3
      ⟨2376, 2377, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_49 :
    m9t05_07b_odBoxOk 3
      ⟨2377, 2378, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_50 :
    m9t05_07b_odBoxOk 3
      ⟨2378, 2379, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_51 :
    m9t05_07b_odBoxOk 3
      ⟨2379, 2380, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_52 :
    m9t05_07b_odBoxOk 3
      ⟨1190, 1191, 256, 50, 20, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_53 :
    m9t05_07b_odBoxOk 3
      ⟨1191, 1192, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_54 :
    m9t05_07b_odBoxOk 3
      ⟨1192, 1193, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_55 :
    m9t05_07b_odBoxOk 3
      ⟨1193, 1194, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_56 :
    m9t05_07b_odBoxOk 3
      ⟨1194, 1195, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_57 :
    m9t05_07b_odBoxOk 3
      ⟨1195, 1196, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_58 :
    m9t05_07b_odBoxOk 3
      ⟨1196, 1197, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_59 :
    m9t05_07b_odBoxOk 3
      ⟨1197, 1198, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_60 :
    m9t05_07b_odBoxOk 3
      ⟨599, 600, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_61 :
    m9t05_07b_odBoxOk 3
      ⟨600, 601, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_62 :
    m9t05_07b_odBoxOk 3
      ⟨601, 602, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_63 :
    m9t05_07b_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_64 :
    m9t05_07b_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_65 :
    m9t05_07b_odBoxOk 3
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_66 :
    m9t05_07b_odBoxOk 3
      ⟨605, 606, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_67 :
    m9t05_07b_odBoxOk 3
      ⟨606, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_68 :
    m9t05_07b_odBoxOk 3
      ⟨607, 608, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_69 :
    m9t05_07b_odBoxOk 3
      ⟨608, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_70 :
    m9t05_07b_odBoxOk 3
      ⟨609, 611, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_71 :
    m9t05_07b_odBoxOk 3
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_72 :
    m9t05_07b_odBoxOk 3
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_73 :
    m9t05_07b_odBoxOk 3
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_74 :
    m9t05_07b_odBoxOk 3
      ⟨617, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_75 :
    m9t05_07b_odBoxOk 3
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_76 :
    m9t05_07b_odBoxOk 3
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_77 :
    m9t05_07b_odBoxOk 3
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_78 :
    m9t05_07b_odBoxOk 3
      ⟨625, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_79 :
    m9t05_07b_odBoxOk 3
      ⟨627, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_80 :
    m9t05_07b_odBoxOk 3
      ⟨629, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_81 :
    m9t05_07b_odBoxOk 3
      ⟨631, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_82 :
    m9t05_07b_odBoxOk 3
      ⟨633, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_83 :
    m9t05_07b_odBoxOk 3
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_84 :
    m9t05_07b_odBoxOk 3
      ⟨637, 641, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_85 :
    m9t05_07b_odBoxOk 3
      ⟨641, 645, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_86 :
    m9t05_07b_odBoxOk 3
      ⟨645, 649, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_87 :
    m9t05_07b_odBoxOk 3
      ⟨649, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_88 :
    m9t05_07b_odBoxOk 3
      ⟨653, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_89 :
    m9t05_07b_odBoxOk 3
      ⟨657, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_90 :
    m9t05_07b_odBoxOk 3
      ⟨661, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_91 :
    m9t05_07b_odBoxOk 3
      ⟨665, 669, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_92 :
    m9t05_07b_odBoxOk 3
      ⟨669, 673, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_93 :
    m9t05_07b_odBoxOk 3
      ⟨673, 677, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_94 :
    m9t05_07b_odBoxOk 3
      ⟨677, 681, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_95 :
    m9t05_07b_odBoxOk 3
      ⟨681, 685, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_96 :
    m9t05_07b_odBoxOk 3
      ⟨685, 689, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_97 :
    m9t05_07b_odBoxOk 3
      ⟨689, 693, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_98 :
    m9t05_07b_odBoxOk 3
      ⟨693, 697, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_99 :
    m9t05_07b_odBoxOk 3
      ⟨697, 701, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_100 :
    m9t05_07b_odBoxOk 3
      ⟨701, 705, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_101 :
    m9t05_07b_odBoxOk 3
      ⟨705, 709, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_102 :
    m9t05_07b_odBoxOk 3
      ⟨709, 713, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_103 :
    m9t05_07b_odBoxOk 3
      ⟨713, 717, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_104 :
    m9t05_07b_odBoxOk 3
      ⟨717, 721, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_105 :
    m9t05_07b_odBoxOk 3
      ⟨721, 725, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_106 :
    m9t05_07b_odBoxOk 3
      ⟨725, 729, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_107 :
    m9t05_07b_odBoxOk 3
      ⟨729, 733, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_108 :
    m9t05_07b_odBoxOk 3
      ⟨733, 737, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_109 :
    m9t05_07b_odBoxOk 3
      ⟨737, 741, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_110 :
    m9t05_07b_odBoxOk 3
      ⟨741, 745, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_111 :
    m9t05_07b_odBoxOk 3
      ⟨745, 749, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_112 :
    m9t05_07b_odBoxOk 3
      ⟨749, 751, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_113 :
    m9t05_07b_odBoxOk 3
      ⟨751, 753, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_114 :
    m9t05_07b_odBoxOk 3
      ⟨753, 755, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_115 :
    m9t05_07b_odBoxOk 3
      ⟨755, 757, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_116 :
    m9t05_07b_odBoxOk 3
      ⟨757, 759, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_117 :
    m9t05_07b_odBoxOk 3
      ⟨759, 761, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_118 :
    m9t05_07b_odBoxOk 3
      ⟨761, 763, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_119 :
    m9t05_07b_odBoxOk 3
      ⟨763, 765, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_120 :
    m9t05_07b_odBoxOk 3
      ⟨765, 767, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_121 :
    m9t05_07b_odBoxOk 3
      ⟨767, 769, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_122 :
    m9t05_07b_odBoxOk 3
      ⟨769, 771, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_123 :
    m9t05_07b_odBoxOk 3
      ⟨771, 773, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_124 :
    m9t05_07b_odBoxOk 3
      ⟨773, 775, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_125 :
    m9t05_07b_odBoxOk 3
      ⟨775, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_126 :
    m9t05_07b_odBoxOk 3
      ⟨777, 779, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_127 :
    m9t05_07b_odBoxOk 3
      ⟨779, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_128 :
    m9t05_07b_odBoxOk 3
      ⟨781, 783, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_129 :
    m9t05_07b_odBoxOk 3
      ⟨783, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_130 :
    m9t05_07b_odBoxOk 3
      ⟨785, 787, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_131 :
    m9t05_07b_odBoxOk 3
      ⟨787, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_132 :
    m9t05_07b_odBoxOk 3
      ⟨789, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_133 :
    m9t05_07b_odBoxOk 3
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_134 :
    m9t05_07b_odBoxOk 3
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_135 :
    m9t05_07b_odBoxOk 3
      ⟨795, 797, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_136 :
    m9t05_07b_odBoxOk 3
      ⟨797, 799, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_137 :
    m9t05_07b_odBoxOk 3
      ⟨799, 801, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_138 :
    m9t05_07b_odBoxOk 3
      ⟨801, 803, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_139 :
    m9t05_07b_odBoxOk 3
      ⟨803, 805, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_140 :
    m9t05_07b_odBoxOk 3
      ⟨805, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_141 :
    m9t05_07b_odBoxOk 3
      ⟨807, 811, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_142 :
    m9t05_07b_odBoxOk 3
      ⟨811, 815, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_143 :
    m9t05_07b_odBoxOk 3
      ⟨815, 819, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_144 :
    m9t05_07b_odBoxOk 3
      ⟨819, 823, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_145 :
    m9t05_07b_odBoxOk 3
      ⟨823, 827, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_146 :
    m9t05_07b_odBoxOk 3
      ⟨827, 831, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_147 :
    m9t05_07b_odBoxOk 3
      ⟨831, 835, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_148 :
    m9t05_07b_odBoxOk 3
      ⟨835, 839, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_149 :
    m9t05_07b_odBoxOk 3
      ⟨839, 843, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_150 :
    m9t05_07b_odBoxOk 3
      ⟨843, 847, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_151 :
    m9t05_07b_odBoxOk 3
      ⟨847, 851, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_152 :
    m9t05_07b_odBoxOk 3
      ⟨851, 855, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_153 :
    m9t05_07b_odBoxOk 3
      ⟨855, 859, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_154 :
    m9t05_07b_odBoxOk 3
      ⟨859, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_155 :
    m9t05_07b_odBoxOk 3
      ⟨867, 875, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_156 :
    m9t05_07b_odBoxOk 3
      ⟨875, 883, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_157 :
    m9t05_07b_odBoxOk 3
      ⟨883, 891, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_158 :
    m9t05_07b_odBoxOk 3
      ⟨891, 899, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_159 :
    m9t05_07b_odBoxOk 3
      ⟨899, 907, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_160 :
    m9t05_07b_odBoxOk 3
      ⟨907, 915, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_161 :
    m9t05_07b_odBoxOk 3
      ⟨915, 923, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_162 :
    m9t05_07b_odBoxOk 3
      ⟨923, 931, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_163 :
    m9t05_07b_odBoxOk 3
      ⟨931, 939, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_164 :
    m9t05_07b_odBoxOk 3
      ⟨939, 947, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_165 :
    m9t05_07b_odBoxOk 3
      ⟨947, 955, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_166 :
    m9t05_07b_odBoxOk 3
      ⟨955, 963, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_167 :
    m9t05_07b_odBoxOk 3
      ⟨963, 971, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_168 :
    m9t05_07b_odBoxOk 3
      ⟨971, 987, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_169 :
    m9t05_07b_odBoxOk 3
      ⟨987, 1003, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_170 :
    m9t05_07b_odBoxOk 3
      ⟨1003, 1019, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_171 :
    m9t05_07b_odBoxOk 3
      ⟨1019, 1035, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_172 :
    m9t05_07b_odBoxOk 3
      ⟨1035, 1051, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_173 :
    m9t05_07b_odBoxOk 3
      ⟨1051, 1067, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_174 :
    m9t05_07b_odBoxOk 3
      ⟨1067, 1083, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_175 :
    m9t05_07b_odBoxOk 3
      ⟨1083, 1099, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_176 :
    m9t05_07b_odBoxOk 3
      ⟨1099, 1115, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_177 :
    m9t05_07b_odBoxOk 3
      ⟨1115, 1131, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_178 :
    m9t05_07b_odBoxOk 3
      ⟨1131, 1147, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_179 :
    m9t05_07b_odBoxOk 3
      ⟨1147, 1163, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_180 :
    m9t05_07b_odBoxOk 3
      ⟨1163, 1179, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_181 :
    m9t05_07b_odBoxOk 3
      ⟨1179, 1195, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_182 :
    m9t05_07b_odBoxOk 3
      ⟨1195, 1211, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_183 :
    m9t05_07b_odBoxOk 3
      ⟨1211, 1243, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_184 :
    m9t05_07b_odBoxOk 3
      ⟨1243, 1275, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_185 :
    m9t05_07b_odBoxOk 3
      ⟨1275, 1307, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_186 :
    m9t05_07b_odBoxOk 3
      ⟨1307, 1339, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_187 :
    m9t05_07b_odBoxOk 3
      ⟨1339, 1371, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_188 :
    m9t05_07b_odBoxOk 3
      ⟨1371, 1403, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_189 :
    m9t05_07b_odBoxOk 3
      ⟨1403, 1435, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_190 :
    m9t05_07b_odBoxOk 3
      ⟨1435, 1467, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_191 :
    m9t05_07b_odBoxOk 3
      ⟨1467, 1499, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_192 :
    m9t05_07b_odBoxOk 3
      ⟨1499, 1531, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_193 :
    m9t05_07b_odBoxOk 3
      ⟨1531, 1563, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_194 :
    m9t05_07b_odBoxOk 3
      ⟨1563, 1595, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_195 :
    m9t05_07b_odBoxOk 3
      ⟨1595, 1627, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_196 :
    m9t05_07b_odBoxOk 3
      ⟨1627, 1691, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_197 :
    m9t05_07b_odBoxOk 3
      ⟨1691, 1755, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_198 :
    m9t05_07b_odBoxOk 3
      ⟨1755, 1819, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_199 :
    m9t05_07b_odBoxOk 3
      ⟨1819, 1883, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_200 :
    m9t05_07b_odBoxOk 3
      ⟨1883, 1947, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_201 :
    m9t05_07b_odBoxOk 3
      ⟨1947, 2011, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_202 :
    m9t05_07b_odBoxOk 3
      ⟨2011, 2075, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_203 :
    m9t05_07b_odBoxOk 3
      ⟨2075, 2139, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_204 :
    m9t05_07b_odBoxOk 3
      ⟨2139, 2203, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_205 :
    m9t05_07b_odBoxOk 3
      ⟨2203, 2267, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_206 :
    m9t05_07b_odBoxOk 3
      ⟨2267, 2331, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_207 :
    m9t05_07b_odBoxOk 3
      ⟨2331, 2459, 128, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_208 :
    m9t05_07b_odBoxOk 3
      ⟨2459, 2587, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_209 :
    m9t05_07b_odBoxOk 3
      ⟨2587, 2715, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_210 :
    m9t05_07b_odBoxOk 3
      ⟨2715, 2843, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_211 :
    m9t05_07b_odBoxOk 3
      ⟨2843, 2971, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_212 :
    m9t05_07b_odBoxOk 3
      ⟨2971, 3099, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_213 :
    m9t05_07b_odBoxOk 3
      ⟨3099, 3227, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_214 :
    m9t05_07b_odBoxOk 3
      ⟨3227, 3355, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_215 :
    m9t05_07b_odBoxOk 3
      ⟨3355, 3483, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_216 :
    m9t05_07b_odBoxOk 3
      ⟨3483, 3611, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_217 :
    m9t05_07b_odBoxOk 3
      ⟨3611, 3867, 128, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_218 :
    m9t05_07b_odBoxOk 3
      ⟨3867, 4123, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_219 :
    m9t05_07b_odBoxOk 3
      ⟨4123, 4379, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_220 :
    m9t05_07b_odBoxOk 3
      ⟨4379, 4635, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_221 :
    m9t05_07b_odBoxOk 3
      ⟨4635, 4891, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_222 :
    m9t05_07b_odBoxOk 3
      ⟨4891, 5147, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_223 :
    m9t05_07b_odBoxOk 3
      ⟨5147, 5403, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_224 :
    m9t05_07b_odBoxOk 3
      ⟨5403, 5659, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_225 :
    m9t05_07b_odBoxOk 3
      ⟨11318, 11803, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_226 :
    m9t05_07b_odBoxOk 3
      ⟨11803, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_07b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_pPos m9t05_07b_pNeg m9t05_07b_pPosCol m9t05_07b_pNegCol
      1033 1034 2787 2788 2000 3
      48 1
      1198 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_pPos m9t05_07b_pNeg m9t05_07b_pPosCol m9t05_07b_pNegCol
      1033 1034 2787 2788 2000 3
      48 1
      4 1 (m9t05_07b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_59 <|
  hr
private theorem m9t05_07b_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_pPos m9t05_07b_pNeg m9t05_07b_pPosCol m9t05_07b_pNegCol
      1033 1034 2787 2788 2000 3
      48 1
      765 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_pPos m9t05_07b_pNeg m9t05_07b_pPosCol m9t05_07b_pNegCol
      1033 1034 2787 2788 2000 3
      48 1
      1198 256 (m9t05_07b_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_119 <|
  hr
private theorem m9t05_07b_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_pPos m9t05_07b_pNeg m9t05_07b_pPosCol m9t05_07b_pNegCol
      1033 1034 2787 2788 2000 3
      48 1
      1163 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_pPos m9t05_07b_pNeg m9t05_07b_pPosCol m9t05_07b_pNegCol
      1033 1034 2787 2788 2000 3
      48 1
      765 128 (m9t05_07b_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_179 <|
  hr
private theorem m9t05_07b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_pPos m9t05_07b_pNeg m9t05_07b_pPosCol m9t05_07b_pNegCol
      1033 1034 2787 2788 2000 3
      48 1
      1163 128 m9t05_07b_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_07b_od3_226 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t05_07b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_07b_pPos m9t05_07b_pNeg m9t05_07b_pPosCol m9t05_07b_pNegCol
      1033 1034 2787 2788 2000 3
      48 1
      4 1 m9t05_07b_od3_boxes = true :=
  m9t05_07b_od3_ok_s0 <|
  m9t05_07b_od3_ok_s1 <|
  m9t05_07b_od3_ok_s2 <|
  m9t05_07b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
