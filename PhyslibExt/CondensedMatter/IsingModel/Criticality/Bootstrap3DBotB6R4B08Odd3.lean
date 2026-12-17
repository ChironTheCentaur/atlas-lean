/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B08Core

/-!
# Mixed Odd Chunk 3 for `[0.51805,0.5184]x[1.3992,1.3994]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r4b_08` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4b_08_od3_0 :
    b6r4b_08_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_1 :
    b6r4b_08_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_2 :
    b6r4b_08_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_3 :
    b6r4b_08_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_4 :
    b6r4b_08_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_5 :
    b6r4b_08_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_6 :
    b6r4b_08_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_7 :
    b6r4b_08_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_8 :
    b6r4b_08_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_9 :
    b6r4b_08_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_10 :
    b6r4b_08_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_11 :
    b6r4b_08_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_12 :
    b6r4b_08_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_13 :
    b6r4b_08_odBoxOk 3
      ⟨281, 283, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_14 :
    b6r4b_08_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_15 :
    b6r4b_08_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_16 :
    b6r4b_08_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_17 :
    b6r4b_08_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_18 :
    b6r4b_08_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_19 :
    b6r4b_08_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_20 :
    b6r4b_08_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_21 :
    b6r4b_08_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_22 :
    b6r4b_08_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_23 :
    b6r4b_08_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_24 :
    b6r4b_08_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_25 :
    b6r4b_08_odBoxOk 3
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_26 :
    b6r4b_08_odBoxOk 3
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_27 :
    b6r4b_08_odBoxOk 3
      ⟨584, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_28 :
    b6r4b_08_odBoxOk 3
      ⟨1170, 1171, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_29 :
    b6r4b_08_odBoxOk 3
      ⟨1171, 1172, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_30 :
    b6r4b_08_odBoxOk 3
      ⟨1172, 1173, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_31 :
    b6r4b_08_odBoxOk 3
      ⟨1173, 1174, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_32 :
    b6r4b_08_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_33 :
    b6r4b_08_odBoxOk 3
      ⟨1175, 1176, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_34 :
    b6r4b_08_odBoxOk 3
      ⟨1176, 1177, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_35 :
    b6r4b_08_odBoxOk 3
      ⟨1177, 1178, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_36 :
    b6r4b_08_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_37 :
    b6r4b_08_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_38 :
    b6r4b_08_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_39 :
    b6r4b_08_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_40 :
    b6r4b_08_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_41 :
    b6r4b_08_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_42 :
    b6r4b_08_odBoxOk 3
      ⟨1184, 1185, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_43 :
    b6r4b_08_odBoxOk 3
      ⟨1185, 1186, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_44 :
    b6r4b_08_odBoxOk 3
      ⟨1186, 1187, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_45 :
    b6r4b_08_odBoxOk 3
      ⟨1187, 1188, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_46 :
    b6r4b_08_odBoxOk 3
      ⟨1188, 1189, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_47 :
    b6r4b_08_odBoxOk 3
      ⟨1189, 1190, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_48 :
    b6r4b_08_odBoxOk 3
      ⟨595, 596, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_49 :
    b6r4b_08_odBoxOk 3
      ⟨596, 597, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_50 :
    b6r4b_08_odBoxOk 3
      ⟨597, 598, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_51 :
    b6r4b_08_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_52 :
    b6r4b_08_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_53 :
    b6r4b_08_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_54 :
    b6r4b_08_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_55 :
    b6r4b_08_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_56 :
    b6r4b_08_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_57 :
    b6r4b_08_odBoxOk 3
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_58 :
    b6r4b_08_odBoxOk 3
      ⟨605, 606, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_59 :
    b6r4b_08_odBoxOk 3
      ⟨606, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_60 :
    b6r4b_08_odBoxOk 3
      ⟨607, 609, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_61 :
    b6r4b_08_odBoxOk 3
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_62 :
    b6r4b_08_odBoxOk 3
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_63 :
    b6r4b_08_odBoxOk 3
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_64 :
    b6r4b_08_odBoxOk 3
      ⟨615, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_65 :
    b6r4b_08_odBoxOk 3
      ⟨617, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_66 :
    b6r4b_08_odBoxOk 3
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_67 :
    b6r4b_08_odBoxOk 3
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_68 :
    b6r4b_08_odBoxOk 3
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_69 :
    b6r4b_08_odBoxOk 3
      ⟨625, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_70 :
    b6r4b_08_odBoxOk 3
      ⟨627, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_71 :
    b6r4b_08_odBoxOk 3
      ⟨629, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_72 :
    b6r4b_08_odBoxOk 3
      ⟨631, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_73 :
    b6r4b_08_odBoxOk 3
      ⟨633, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_74 :
    b6r4b_08_odBoxOk 3
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_75 :
    b6r4b_08_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_76 :
    b6r4b_08_odBoxOk 3
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_77 :
    b6r4b_08_odBoxOk 3
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_78 :
    b6r4b_08_odBoxOk 3
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_79 :
    b6r4b_08_odBoxOk 3
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_80 :
    b6r4b_08_odBoxOk 3
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_81 :
    b6r4b_08_odBoxOk 3
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_82 :
    b6r4b_08_odBoxOk 3
      ⟨651, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_83 :
    b6r4b_08_odBoxOk 3
      ⟨653, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_84 :
    b6r4b_08_odBoxOk 3
      ⟨655, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_85 :
    b6r4b_08_odBoxOk 3
      ⟨657, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_86 :
    b6r4b_08_odBoxOk 3
      ⟨659, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_87 :
    b6r4b_08_odBoxOk 3
      ⟨661, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_88 :
    b6r4b_08_odBoxOk 3
      ⟨663, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_89 :
    b6r4b_08_odBoxOk 3
      ⟨665, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_90 :
    b6r4b_08_odBoxOk 3
      ⟨667, 669, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_91 :
    b6r4b_08_odBoxOk 3
      ⟨669, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_92 :
    b6r4b_08_odBoxOk 3
      ⟨671, 673, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_93 :
    b6r4b_08_odBoxOk 3
      ⟨673, 675, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_94 :
    b6r4b_08_odBoxOk 3
      ⟨675, 677, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_95 :
    b6r4b_08_odBoxOk 3
      ⟨677, 679, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_96 :
    b6r4b_08_odBoxOk 3
      ⟨679, 681, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_97 :
    b6r4b_08_odBoxOk 3
      ⟨681, 683, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_98 :
    b6r4b_08_odBoxOk 3
      ⟨683, 685, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_99 :
    b6r4b_08_odBoxOk 3
      ⟨685, 687, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_100 :
    b6r4b_08_odBoxOk 3
      ⟨687, 689, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_101 :
    b6r4b_08_odBoxOk 3
      ⟨689, 691, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_102 :
    b6r4b_08_odBoxOk 3
      ⟨691, 693, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_103 :
    b6r4b_08_odBoxOk 3
      ⟨693, 695, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_104 :
    b6r4b_08_odBoxOk 3
      ⟨695, 697, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_105 :
    b6r4b_08_odBoxOk 3
      ⟨697, 699, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_106 :
    b6r4b_08_odBoxOk 3
      ⟨699, 701, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_107 :
    b6r4b_08_odBoxOk 3
      ⟨701, 703, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_108 :
    b6r4b_08_odBoxOk 3
      ⟨703, 705, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_109 :
    b6r4b_08_odBoxOk 3
      ⟨705, 707, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_110 :
    b6r4b_08_odBoxOk 3
      ⟨707, 709, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_111 :
    b6r4b_08_odBoxOk 3
      ⟨709, 711, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_112 :
    b6r4b_08_odBoxOk 3
      ⟨711, 713, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_113 :
    b6r4b_08_odBoxOk 3
      ⟨713, 715, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_114 :
    b6r4b_08_odBoxOk 3
      ⟨715, 717, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_115 :
    b6r4b_08_odBoxOk 3
      ⟨717, 719, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_116 :
    b6r4b_08_odBoxOk 3
      ⟨719, 721, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_117 :
    b6r4b_08_odBoxOk 3
      ⟨721, 723, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_118 :
    b6r4b_08_odBoxOk 3
      ⟨723, 725, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_119 :
    b6r4b_08_odBoxOk 3
      ⟨725, 727, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_120 :
    b6r4b_08_odBoxOk 3
      ⟨727, 729, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_121 :
    b6r4b_08_odBoxOk 3
      ⟨729, 731, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_122 :
    b6r4b_08_odBoxOk 3
      ⟨731, 733, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_123 :
    b6r4b_08_odBoxOk 3
      ⟨733, 735, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_124 :
    b6r4b_08_odBoxOk 3
      ⟨735, 739, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_125 :
    b6r4b_08_odBoxOk 3
      ⟨739, 743, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_126 :
    b6r4b_08_odBoxOk 3
      ⟨743, 747, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_127 :
    b6r4b_08_odBoxOk 3
      ⟨747, 751, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_128 :
    b6r4b_08_odBoxOk 3
      ⟨751, 755, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_129 :
    b6r4b_08_odBoxOk 3
      ⟨755, 759, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_130 :
    b6r4b_08_odBoxOk 3
      ⟨759, 763, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_131 :
    b6r4b_08_odBoxOk 3
      ⟨763, 767, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_132 :
    b6r4b_08_odBoxOk 3
      ⟨767, 771, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_133 :
    b6r4b_08_odBoxOk 3
      ⟨771, 775, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_134 :
    b6r4b_08_odBoxOk 3
      ⟨775, 779, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_135 :
    b6r4b_08_odBoxOk 3
      ⟨779, 783, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_136 :
    b6r4b_08_odBoxOk 3
      ⟨783, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_137 :
    b6r4b_08_odBoxOk 3
      ⟨791, 799, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_138 :
    b6r4b_08_odBoxOk 3
      ⟨799, 807, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_139 :
    b6r4b_08_odBoxOk 3
      ⟨807, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_140 :
    b6r4b_08_odBoxOk 3
      ⟨815, 823, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_141 :
    b6r4b_08_odBoxOk 3
      ⟨823, 831, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_142 :
    b6r4b_08_odBoxOk 3
      ⟨831, 839, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_143 :
    b6r4b_08_odBoxOk 3
      ⟨839, 847, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_144 :
    b6r4b_08_odBoxOk 3
      ⟨847, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_145 :
    b6r4b_08_odBoxOk 3
      ⟨855, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_146 :
    b6r4b_08_odBoxOk 3
      ⟨863, 871, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_147 :
    b6r4b_08_odBoxOk 3
      ⟨871, 879, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_148 :
    b6r4b_08_odBoxOk 3
      ⟨879, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_149 :
    b6r4b_08_odBoxOk 3
      ⟨895, 911, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_150 :
    b6r4b_08_odBoxOk 3
      ⟨911, 927, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_151 :
    b6r4b_08_odBoxOk 3
      ⟨927, 943, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_152 :
    b6r4b_08_odBoxOk 3
      ⟨943, 959, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_153 :
    b6r4b_08_odBoxOk 3
      ⟨959, 975, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_154 :
    b6r4b_08_odBoxOk 3
      ⟨975, 991, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_155 :
    b6r4b_08_odBoxOk 3
      ⟨991, 1007, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_156 :
    b6r4b_08_odBoxOk 3
      ⟨1007, 1023, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_157 :
    b6r4b_08_odBoxOk 3
      ⟨1023, 1039, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_158 :
    b6r4b_08_odBoxOk 3
      ⟨1039, 1055, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_159 :
    b6r4b_08_odBoxOk 3
      ⟨1055, 1071, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_160 :
    b6r4b_08_odBoxOk 3
      ⟨1071, 1087, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_161 :
    b6r4b_08_odBoxOk 3
      ⟨1087, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_162 :
    b6r4b_08_odBoxOk 3
      ⟨1103, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_163 :
    b6r4b_08_odBoxOk 3
      ⟨1119, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_164 :
    b6r4b_08_odBoxOk 3
      ⟨1135, 1151, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_165 :
    b6r4b_08_odBoxOk 3
      ⟨1151, 1183, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_166 :
    b6r4b_08_odBoxOk 3
      ⟨1183, 1215, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_167 :
    b6r4b_08_odBoxOk 3
      ⟨1215, 1247, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_168 :
    b6r4b_08_odBoxOk 3
      ⟨1247, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_169 :
    b6r4b_08_odBoxOk 3
      ⟨1279, 1311, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_170 :
    b6r4b_08_odBoxOk 3
      ⟨1311, 1343, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_171 :
    b6r4b_08_odBoxOk 3
      ⟨1343, 1375, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_172 :
    b6r4b_08_odBoxOk 3
      ⟨1375, 1407, 128, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_173 :
    b6r4b_08_odBoxOk 3
      ⟨1407, 1439, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_174 :
    b6r4b_08_odBoxOk 3
      ⟨1439, 1471, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_175 :
    b6r4b_08_odBoxOk 3
      ⟨1471, 1503, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_176 :
    b6r4b_08_odBoxOk 3
      ⟨1503, 1535, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_177 :
    b6r4b_08_odBoxOk 3
      ⟨1535, 1567, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_178 :
    b6r4b_08_odBoxOk 3
      ⟨1567, 1599, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_179 :
    b6r4b_08_odBoxOk 3
      ⟨1599, 1631, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_180 :
    b6r4b_08_odBoxOk 3
      ⟨1631, 1663, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_181 :
    b6r4b_08_odBoxOk 3
      ⟨1663, 1695, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_182 :
    b6r4b_08_odBoxOk 3
      ⟨1695, 1727, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_183 :
    b6r4b_08_odBoxOk 3
      ⟨1727, 1759, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_184 :
    b6r4b_08_odBoxOk 3
      ⟨1759, 1823, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_185 :
    b6r4b_08_odBoxOk 3
      ⟨1823, 1887, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_186 :
    b6r4b_08_odBoxOk 3
      ⟨1887, 1951, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_187 :
    b6r4b_08_odBoxOk 3
      ⟨1951, 2015, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_188 :
    b6r4b_08_odBoxOk 3
      ⟨2015, 2079, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_189 :
    b6r4b_08_odBoxOk 3
      ⟨2079, 2143, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_190 :
    b6r4b_08_odBoxOk 3
      ⟨2143, 2207, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_191 :
    b6r4b_08_odBoxOk 3
      ⟨2207, 2271, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_192 :
    b6r4b_08_odBoxOk 3
      ⟨2271, 2335, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_193 :
    b6r4b_08_odBoxOk 3
      ⟨2335, 2399, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_194 :
    b6r4b_08_odBoxOk 3
      ⟨2399, 2463, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_195 :
    b6r4b_08_odBoxOk 3
      ⟨2463, 2527, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_196 :
    b6r4b_08_odBoxOk 3
      ⟨2527, 2655, 128, 29, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_197 :
    b6r4b_08_odBoxOk 3
      ⟨2655, 2783, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_198 :
    b6r4b_08_odBoxOk 3
      ⟨2783, 2911, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_199 :
    b6r4b_08_odBoxOk 3
      ⟨2911, 3039, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_200 :
    b6r4b_08_odBoxOk 3
      ⟨3039, 3167, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_201 :
    b6r4b_08_odBoxOk 3
      ⟨3167, 3295, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_202 :
    b6r4b_08_odBoxOk 3
      ⟨3295, 3423, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_203 :
    b6r4b_08_odBoxOk 3
      ⟨3423, 3551, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_204 :
    b6r4b_08_odBoxOk 3
      ⟨3551, 3679, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_205 :
    b6r4b_08_odBoxOk 3
      ⟨3679, 3807, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_206 :
    b6r4b_08_odBoxOk 3
      ⟨3807, 4063, 128, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_207 :
    b6r4b_08_odBoxOk 3
      ⟨4063, 4319, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_208 :
    b6r4b_08_odBoxOk 3
      ⟨4319, 4575, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_209 :
    b6r4b_08_odBoxOk 3
      ⟨4575, 4831, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_210 :
    b6r4b_08_odBoxOk 3
      ⟨4831, 5087, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_211 :
    b6r4b_08_odBoxOk 3
      ⟨5087, 5343, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_212 :
    b6r4b_08_odBoxOk 3
      ⟨5343, 5599, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_213 :
    b6r4b_08_odBoxOk 3
      ⟨5599, 5855, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_214 :
    b6r4b_08_odBoxOk 3
      ⟨5855, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_08_pPos b6r4b_08_pNeg b6r4b_08_pPosCol b6r4b_08_pNegCol
      10361 10368 27984 27988 20000 3
      48 1
      607 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_08_pPos b6r4b_08_pNeg b6r4b_08_pPosCol b6r4b_08_pNegCol
      10361 10368 27984 27988 20000 3
      48 1
      4 1 (b6r4b_08_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_59 <|
  hr
private theorem b6r4b_08_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_08_pPos b6r4b_08_pNeg b6r4b_08_pPosCol b6r4b_08_pNegCol
      10361 10368 27984 27988 20000 3
      48 1
      727 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_08_pPos b6r4b_08_pNeg b6r4b_08_pPosCol b6r4b_08_pNegCol
      10361 10368 27984 27988 20000 3
      48 1
      607 128 (b6r4b_08_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_119 <|
  hr
private theorem b6r4b_08_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_08_pPos b6r4b_08_pNeg b6r4b_08_pPosCol b6r4b_08_pNegCol
      10361 10368 27984 27988 20000 3
      48 1
      1631 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_08_pPos b6r4b_08_pNeg b6r4b_08_pPosCol b6r4b_08_pNegCol
      10361 10368 27984 27988 20000 3
      48 1
      727 128 (b6r4b_08_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_179 <|
  hr
private theorem b6r4b_08_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_08_pPos b6r4b_08_pNeg b6r4b_08_pPosCol b6r4b_08_pNegCol
      10361 10368 27984 27988 20000 3
      48 1
      1631 128 b6r4b_08_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od3_214 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4b_08_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_08_pPos b6r4b_08_pNeg b6r4b_08_pPosCol b6r4b_08_pNegCol
      10361 10368 27984 27988 20000 3
      48 1
      4 1 b6r4b_08_od3_boxes = true :=
  b6r4b_08_od3_ok_s0 <|
  b6r4b_08_od3_ok_s1 <|
  b6r4b_08_od3_ok_s2 <|
  b6r4b_08_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
