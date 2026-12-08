/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS29Core

/-!
# Single Spin Chunk 3 for `[0.505850, 0.505940] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS29` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS29_sp8_0 :
    ltS29_boxOk 8 ⟨9216, 9217, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_1 :
    ltS29_boxOk 8 ⟨9217, 9218, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_2 :
    ltS29_boxOk 8 ⟨9218, 9219, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_3 :
    ltS29_boxOk 8 ⟨18438, 18439, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_4 :
    ltS29_boxOk 8 ⟨18439, 18440, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_5 :
    ltS29_boxOk 8 ⟨18440, 18441, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_6 :
    ltS29_boxOk 8 ⟨18441, 18442, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_7 :
    ltS29_boxOk 8 ⟨18442, 18443, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_8 :
    ltS29_boxOk 8 ⟨18443, 18444, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_9 :
    ltS29_boxOk 8 ⟨18444, 18445, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_10 :
    ltS29_boxOk 8 ⟨18445, 18446, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_11 :
    ltS29_boxOk 8 ⟨18446, 18447, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_12 :
    ltS29_boxOk 8 ⟨18447, 18448, 2048, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_13 :
    ltS29_boxOk 8 ⟨9224, 9225, 1024, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_14 :
    ltS29_boxOk 8 ⟨9225, 9226, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_15 :
    ltS29_boxOk 8 ⟨9226, 9227, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_16 :
    ltS29_boxOk 8 ⟨9227, 9228, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_17 :
    ltS29_boxOk 8 ⟨9228, 9229, 1024, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_18 :
    ltS29_boxOk 8 ⟨9229, 9230, 1024, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_19 :
    ltS29_boxOk 8 ⟨4615, 4616, 512, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_20 :
    ltS29_boxOk 8 ⟨4616, 4617, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_21 :
    ltS29_boxOk 8 ⟨4617, 4618, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_22 :
    ltS29_boxOk 8 ⟨4618, 4619, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_23 :
    ltS29_boxOk 8 ⟨4619, 4620, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_24 :
    ltS29_boxOk 8 ⟨4620, 4621, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_25 :
    ltS29_boxOk 8 ⟨4621, 4622, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_26 :
    ltS29_boxOk 8 ⟨4622, 4623, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_27 :
    ltS29_boxOk 8 ⟨4623, 4624, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_28 :
    ltS29_boxOk 8 ⟨2312, 2313, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_29 :
    ltS29_boxOk 8 ⟨2313, 2314, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_30 :
    ltS29_boxOk 8 ⟨2314, 2315, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_31 :
    ltS29_boxOk 8 ⟨2315, 2316, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_32 :
    ltS29_boxOk 8 ⟨2316, 2317, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_33 :
    ltS29_boxOk 8 ⟨2317, 2318, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_34 :
    ltS29_boxOk 8 ⟨2318, 2319, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_35 :
    ltS29_boxOk 8 ⟨2319, 2320, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_36 :
    ltS29_boxOk 8 ⟨2320, 2321, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_37 :
    ltS29_boxOk 8 ⟨2321, 2322, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_38 :
    ltS29_boxOk 8 ⟨2322, 2323, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_39 :
    ltS29_boxOk 8 ⟨2323, 2324, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_40 :
    ltS29_boxOk 8 ⟨1162, 1163, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_41 :
    ltS29_boxOk 8 ⟨1163, 1164, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_42 :
    ltS29_boxOk 8 ⟨1164, 1165, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_43 :
    ltS29_boxOk 8 ⟨1165, 1166, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_44 :
    ltS29_boxOk 8 ⟨1166, 1167, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_45 :
    ltS29_boxOk 8 ⟨1167, 1168, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_46 :
    ltS29_boxOk 8 ⟨1168, 1169, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_47 :
    ltS29_boxOk 8 ⟨1169, 1170, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_48 :
    ltS29_boxOk 8 ⟨1170, 1171, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_49 :
    ltS29_boxOk 8 ⟨1171, 1172, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_50 :
    ltS29_boxOk 8 ⟨1172, 1173, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_51 :
    ltS29_boxOk 8 ⟨1173, 1174, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_52 :
    ltS29_boxOk 8 ⟨1174, 1175, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_53 :
    ltS29_boxOk 8 ⟨1175, 1176, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_54 :
    ltS29_boxOk 8 ⟨1176, 1177, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_55 :
    ltS29_boxOk 8 ⟨1177, 1178, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_56 :
    ltS29_boxOk 8 ⟨1178, 1179, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_57 :
    ltS29_boxOk 8 ⟨1179, 1180, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_58 :
    ltS29_boxOk 8 ⟨1180, 1181, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_59 :
    ltS29_boxOk 8 ⟨1181, 1182, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_60 :
    ltS29_boxOk 8 ⟨591, 592, 64, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_61 :
    ltS29_boxOk 8 ⟨592, 593, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_62 :
    ltS29_boxOk 8 ⟨593, 594, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_63 :
    ltS29_boxOk 8 ⟨594, 595, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_64 :
    ltS29_boxOk 8 ⟨595, 596, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_65 :
    ltS29_boxOk 8 ⟨596, 597, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_66 :
    ltS29_boxOk 8 ⟨597, 598, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_67 :
    ltS29_boxOk 8 ⟨598, 599, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_68 :
    ltS29_boxOk 8 ⟨599, 600, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_69 :
    ltS29_boxOk 8 ⟨600, 601, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_70 :
    ltS29_boxOk 8 ⟨601, 602, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_71 :
    ltS29_boxOk 8 ⟨602, 603, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_72 :
    ltS29_boxOk 8 ⟨603, 604, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_73 :
    ltS29_boxOk 8 ⟨604, 605, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_74 :
    ltS29_boxOk 8 ⟨605, 606, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_75 :
    ltS29_boxOk 8 ⟨606, 607, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_76 :
    ltS29_boxOk 8 ⟨607, 608, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_77 :
    ltS29_boxOk 8 ⟨608, 609, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_78 :
    ltS29_boxOk 8 ⟨609, 610, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_79 :
    ltS29_boxOk 8 ⟨610, 611, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_80 :
    ltS29_boxOk 8 ⟨611, 612, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_81 :
    ltS29_boxOk 8 ⟨612, 613, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_82 :
    ltS29_boxOk 8 ⟨613, 614, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_83 :
    ltS29_boxOk 8 ⟨614, 615, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_84 :
    ltS29_boxOk 8 ⟨615, 616, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_85 :
    ltS29_boxOk 8 ⟨616, 617, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_86 :
    ltS29_boxOk 8 ⟨617, 618, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_87 :
    ltS29_boxOk 8 ⟨618, 619, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_88 :
    ltS29_boxOk 8 ⟨619, 620, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_89 :
    ltS29_boxOk 8 ⟨620, 621, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_90 :
    ltS29_boxOk 8 ⟨621, 622, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_91 :
    ltS29_boxOk 8 ⟨622, 623, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_92 :
    ltS29_boxOk 8 ⟨623, 624, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_93 :
    ltS29_boxOk 8 ⟨624, 625, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_94 :
    ltS29_boxOk 8 ⟨625, 626, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_95 :
    ltS29_boxOk 8 ⟨626, 627, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_96 :
    ltS29_boxOk 8 ⟨627, 628, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_97 :
    ltS29_boxOk 8 ⟨628, 629, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_98 :
    ltS29_boxOk 8 ⟨629, 630, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_99 :
    ltS29_boxOk 8 ⟨630, 631, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_100 :
    ltS29_boxOk 8 ⟨631, 632, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_101 :
    ltS29_boxOk 8 ⟨632, 633, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_102 :
    ltS29_boxOk 8 ⟨633, 634, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_103 :
    ltS29_boxOk 8 ⟨634, 635, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_104 :
    ltS29_boxOk 8 ⟨635, 636, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_105 :
    ltS29_boxOk 8 ⟨636, 637, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_106 :
    ltS29_boxOk 8 ⟨637, 638, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_107 :
    ltS29_boxOk 8 ⟨638, 639, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_108 :
    ltS29_boxOk 8 ⟨639, 640, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_109 :
    ltS29_boxOk 8 ⟨640, 641, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_110 :
    ltS29_boxOk 8 ⟨641, 642, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_111 :
    ltS29_boxOk 8 ⟨642, 643, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_112 :
    ltS29_boxOk 8 ⟨643, 644, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_113 :
    ltS29_boxOk 8 ⟨644, 645, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_114 :
    ltS29_boxOk 8 ⟨645, 646, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_115 :
    ltS29_boxOk 8 ⟨646, 647, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_116 :
    ltS29_boxOk 8 ⟨647, 648, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_117 :
    ltS29_boxOk 8 ⟨648, 649, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_118 :
    ltS29_boxOk 8 ⟨649, 650, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_119 :
    ltS29_boxOk 8 ⟨650, 651, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_120 :
    ltS29_boxOk 8 ⟨651, 652, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_121 :
    ltS29_boxOk 8 ⟨652, 653, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_122 :
    ltS29_boxOk 8 ⟨653, 654, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_123 :
    ltS29_boxOk 8 ⟨654, 655, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_124 :
    ltS29_boxOk 8 ⟨655, 656, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_125 :
    ltS29_boxOk 8 ⟨656, 657, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_126 :
    ltS29_boxOk 8 ⟨657, 658, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_127 :
    ltS29_boxOk 8 ⟨658, 659, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_128 :
    ltS29_boxOk 8 ⟨659, 660, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_129 :
    ltS29_boxOk 8 ⟨660, 661, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_130 :
    ltS29_boxOk 8 ⟨661, 662, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_131 :
    ltS29_boxOk 8 ⟨662, 663, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_132 :
    ltS29_boxOk 8 ⟨663, 664, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_133 :
    ltS29_boxOk 8 ⟨664, 665, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_134 :
    ltS29_boxOk 8 ⟨665, 666, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_135 :
    ltS29_boxOk 8 ⟨666, 667, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_136 :
    ltS29_boxOk 8 ⟨667, 668, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_137 :
    ltS29_boxOk 8 ⟨668, 669, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_138 :
    ltS29_boxOk 8 ⟨669, 670, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_139 :
    ltS29_boxOk 8 ⟨670, 671, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_140 :
    ltS29_boxOk 8 ⟨671, 672, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_141 :
    ltS29_boxOk 8 ⟨672, 673, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_142 :
    ltS29_boxOk 8 ⟨673, 674, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_143 :
    ltS29_boxOk 8 ⟨674, 675, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_144 :
    ltS29_boxOk 8 ⟨675, 676, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_145 :
    ltS29_boxOk 8 ⟨676, 677, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_146 :
    ltS29_boxOk 8 ⟨677, 678, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_147 :
    ltS29_boxOk 8 ⟨678, 679, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_148 :
    ltS29_boxOk 8 ⟨679, 680, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_149 :
    ltS29_boxOk 8 ⟨1360, 1361, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_150 :
    ltS29_boxOk 8 ⟨1361, 1362, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_151 :
    ltS29_boxOk 8 ⟨1362, 1363, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_152 :
    ltS29_boxOk 8 ⟨1363, 1364, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_153 :
    ltS29_boxOk 8 ⟨1364, 1365, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_154 :
    ltS29_boxOk 8 ⟨1365, 1366, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_155 :
    ltS29_boxOk 8 ⟨1366, 1367, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_156 :
    ltS29_boxOk 8 ⟨1367, 1368, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_157 :
    ltS29_boxOk 8 ⟨1368, 1369, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_158 :
    ltS29_boxOk 8 ⟨1369, 1370, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_159 :
    ltS29_boxOk 8 ⟨1370, 1371, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_160 :
    ltS29_boxOk 8 ⟨1371, 1372, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_161 :
    ltS29_boxOk 8 ⟨1372, 1373, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_162 :
    ltS29_boxOk 8 ⟨1373, 1374, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_163 :
    ltS29_boxOk 8 ⟨1374, 1375, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_164 :
    ltS29_boxOk 8 ⟨1375, 1376, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_165 :
    ltS29_boxOk 8 ⟨1376, 1377, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_166 :
    ltS29_boxOk 8 ⟨1377, 1378, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_167 :
    ltS29_boxOk 8 ⟨1378, 1379, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_168 :
    ltS29_boxOk 8 ⟨1379, 1380, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_169 :
    ltS29_boxOk 8 ⟨1380, 1381, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_170 :
    ltS29_boxOk 8 ⟨1381, 1382, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_171 :
    ltS29_boxOk 8 ⟨1382, 1383, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_172 :
    ltS29_boxOk 8 ⟨1383, 1384, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_173 :
    ltS29_boxOk 8 ⟨1384, 1385, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_174 :
    ltS29_boxOk 8 ⟨1385, 1386, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_175 :
    ltS29_boxOk 8 ⟨1386, 1387, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_176 :
    ltS29_boxOk 8 ⟨1387, 1388, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_177 :
    ltS29_boxOk 8 ⟨1388, 1389, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_178 :
    ltS29_boxOk 8 ⟨1389, 1390, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_179 :
    ltS29_boxOk 8 ⟨2780, 2781, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_180 :
    ltS29_boxOk 8 ⟨2781, 2782, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_181 :
    ltS29_boxOk 8 ⟨2782, 2783, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_182 :
    ltS29_boxOk 8 ⟨2783, 2784, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_183 :
    ltS29_boxOk 8 ⟨2784, 2785, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_184 :
    ltS29_boxOk 8 ⟨2785, 2786, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_185 :
    ltS29_boxOk 8 ⟨2786, 2787, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_186 :
    ltS29_boxOk 8 ⟨2787, 2788, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_187 :
    ltS29_boxOk 8 ⟨2788, 2789, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_188 :
    ltS29_boxOk 8 ⟨2789, 2790, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_189 :
    ltS29_boxOk 8 ⟨2790, 2791, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_190 :
    ltS29_boxOk 8 ⟨2791, 2792, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_191 :
    ltS29_boxOk 8 ⟨2792, 2793, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_192 :
    ltS29_boxOk 8 ⟨2793, 2794, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_193 :
    ltS29_boxOk 8 ⟨2794, 2795, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_194 :
    ltS29_boxOk 8 ⟨2795, 2796, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_195 :
    ltS29_boxOk 8 ⟨2796, 2797, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_196 :
    ltS29_boxOk 8 ⟨2797, 2798, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_197 :
    ltS29_boxOk 8 ⟨2798, 2799, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_198 :
    ltS29_boxOk 8 ⟨2799, 2800, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_199 :
    ltS29_boxOk 8 ⟨2800, 2801, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_200 :
    ltS29_boxOk 8 ⟨2801, 2802, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_201 :
    ltS29_boxOk 8 ⟨2802, 2803, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_202 :
    ltS29_boxOk 8 ⟨2803, 2804, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_203 :
    ltS29_boxOk 8 ⟨2804, 2805, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_204 :
    ltS29_boxOk 8 ⟨2805, 2806, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_205 :
    ltS29_boxOk 8 ⟨2806, 2807, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_206 :
    ltS29_boxOk 8 ⟨2807, 2808, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_207 :
    ltS29_boxOk 8 ⟨2808, 2809, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_208 :
    ltS29_boxOk 8 ⟨2809, 2810, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_209 :
    ltS29_boxOk 8 ⟨2810, 2811, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_210 :
    ltS29_boxOk 8 ⟨2811, 2812, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_211 :
    ltS29_boxOk 8 ⟨2812, 2813, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_212 :
    ltS29_boxOk 8 ⟨2813, 2814, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_213 :
    ltS29_boxOk 8 ⟨2814, 2815, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_214 :
    ltS29_boxOk 8 ⟨2815, 2816, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_215 :
    ltS29_boxOk 8 ⟨2816, 2817, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_216 :
    ltS29_boxOk 8 ⟨2817, 2818, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_217 :
    ltS29_boxOk 8 ⟨2818, 2819, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_218 :
    ltS29_boxOk 8 ⟨2819, 2820, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_219 :
    ltS29_boxOk 8 ⟨2820, 2821, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_220 :
    ltS29_boxOk 8 ⟨2821, 2822, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_221 :
    ltS29_boxOk 8 ⟨2822, 2823, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_222 :
    ltS29_boxOk 8 ⟨2823, 2824, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_223 :
    ltS29_boxOk 8 ⟨2824, 2825, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_224 :
    ltS29_boxOk 8 ⟨2825, 2826, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_225 :
    ltS29_boxOk 8 ⟨2826, 2827, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_226 :
    ltS29_boxOk 8 ⟨2827, 2828, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_227 :
    ltS29_boxOk 8 ⟨2828, 2829, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_228 :
    ltS29_boxOk 8 ⟨2829, 2830, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_229 :
    ltS29_boxOk 8 ⟨2830, 2831, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_230 :
    ltS29_boxOk 8 ⟨2831, 2832, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_231 :
    ltS29_boxOk 8 ⟨1416, 1417, 128, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_232 :
    ltS29_boxOk 8 ⟨1417, 1418, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_233 :
    ltS29_boxOk 8 ⟨1418, 1419, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_234 :
    ltS29_boxOk 8 ⟨1419, 1420, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_235 :
    ltS29_boxOk 8 ⟨1420, 1421, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_236 :
    ltS29_boxOk 8 ⟨1421, 1422, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_237 :
    ltS29_boxOk 8 ⟨1422, 1423, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_238 :
    ltS29_boxOk 8 ⟨1423, 1424, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_239 :
    ltS29_boxOk 8 ⟨1424, 1425, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_240 :
    ltS29_boxOk 8 ⟨1425, 1426, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_241 :
    ltS29_boxOk 8 ⟨1426, 1427, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_242 :
    ltS29_boxOk 8 ⟨1427, 1428, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_243 :
    ltS29_boxOk 8 ⟨1428, 1429, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_244 :
    ltS29_boxOk 8 ⟨1429, 1430, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_245 :
    ltS29_boxOk 8 ⟨1430, 1431, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_246 :
    ltS29_boxOk 8 ⟨1431, 1432, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_247 :
    ltS29_boxOk 8 ⟨1432, 1433, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_248 :
    ltS29_boxOk 8 ⟨1433, 1434, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_249 :
    ltS29_boxOk 8 ⟨1434, 1435, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_250 :
    ltS29_boxOk 8 ⟨1435, 1436, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_251 :
    ltS29_boxOk 8 ⟨1436, 1437, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_252 :
    ltS29_boxOk 8 ⟨1437, 1438, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_253 :
    ltS29_boxOk 8 ⟨1438, 1439, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_254 :
    ltS29_boxOk 8 ⟨1439, 1440, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_255 :
    ltS29_boxOk 8 ⟨720, 721, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_256 :
    ltS29_boxOk 8 ⟨721, 722, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_257 :
    ltS29_boxOk 8 ⟨722, 723, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_258 :
    ltS29_boxOk 8 ⟨723, 724, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_259 :
    ltS29_boxOk 8 ⟨724, 725, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_260 :
    ltS29_boxOk 8 ⟨725, 726, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_261 :
    ltS29_boxOk 8 ⟨726, 727, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_262 :
    ltS29_boxOk 8 ⟨727, 728, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_263 :
    ltS29_boxOk 8 ⟨728, 729, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_264 :
    ltS29_boxOk 8 ⟨729, 730, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_265 :
    ltS29_boxOk 8 ⟨730, 731, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_266 :
    ltS29_boxOk 8 ⟨731, 732, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_267 :
    ltS29_boxOk 8 ⟨732, 733, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_268 :
    ltS29_boxOk 8 ⟨733, 734, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_269 :
    ltS29_boxOk 8 ⟨734, 735, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_270 :
    ltS29_boxOk 8 ⟨735, 736, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_271 :
    ltS29_boxOk 8 ⟨736, 737, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_272 :
    ltS29_boxOk 8 ⟨737, 738, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_273 :
    ltS29_boxOk 8 ⟨738, 739, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_274 :
    ltS29_boxOk 8 ⟨739, 740, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_275 :
    ltS29_boxOk 8 ⟨740, 741, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_276 :
    ltS29_boxOk 8 ⟨741, 742, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_277 :
    ltS29_boxOk 8 ⟨742, 743, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_278 :
    ltS29_boxOk 8 ⟨743, 744, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_279 :
    ltS29_boxOk 8 ⟨744, 745, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_280 :
    ltS29_boxOk 8 ⟨745, 746, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_281 :
    ltS29_boxOk 8 ⟨746, 747, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_282 :
    ltS29_boxOk 8 ⟨747, 748, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_283 :
    ltS29_boxOk 8 ⟨374, 375, 32, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_284 :
    ltS29_boxOk 8 ⟨375, 376, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_285 :
    ltS29_boxOk 8 ⟨376, 377, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_286 :
    ltS29_boxOk 8 ⟨377, 378, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_287 :
    ltS29_boxOk 8 ⟨378, 379, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_288 :
    ltS29_boxOk 8 ⟨379, 380, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_289 :
    ltS29_boxOk 8 ⟨380, 381, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_290 :
    ltS29_boxOk 8 ⟨381, 382, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_291 :
    ltS29_boxOk 8 ⟨382, 383, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_292 :
    ltS29_boxOk 8 ⟨383, 384, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_293 :
    ltS29_boxOk 8 ⟨384, 385, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_294 :
    ltS29_boxOk 8 ⟨385, 386, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_295 :
    ltS29_boxOk 8 ⟨386, 387, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_296 :
    ltS29_boxOk 8 ⟨387, 388, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_297 :
    ltS29_boxOk 8 ⟨388, 389, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_298 :
    ltS29_boxOk 8 ⟨389, 390, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_299 :
    ltS29_boxOk 8 ⟨390, 391, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_300 :
    ltS29_boxOk 8 ⟨391, 392, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_301 :
    ltS29_boxOk 8 ⟨392, 393, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_302 :
    ltS29_boxOk 8 ⟨393, 394, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_303 :
    ltS29_boxOk 8 ⟨394, 395, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_304 :
    ltS29_boxOk 8 ⟨395, 396, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_305 :
    ltS29_boxOk 8 ⟨396, 397, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_306 :
    ltS29_boxOk 8 ⟨397, 398, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_307 :
    ltS29_boxOk 8 ⟨398, 399, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_308 :
    ltS29_boxOk 8 ⟨399, 400, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_309 :
    ltS29_boxOk 8 ⟨400, 401, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_310 :
    ltS29_boxOk 8 ⟨401, 402, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_311 :
    ltS29_boxOk 8 ⟨402, 403, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_312 :
    ltS29_boxOk 8 ⟨403, 404, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_313 :
    ltS29_boxOk 8 ⟨404, 405, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_314 :
    ltS29_boxOk 8 ⟨405, 406, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_315 :
    ltS29_boxOk 8 ⟨406, 407, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_316 :
    ltS29_boxOk 8 ⟨407, 409, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_317 :
    ltS29_boxOk 8 ⟨409, 411, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_318 :
    ltS29_boxOk 8 ⟨411, 413, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_319 :
    ltS29_boxOk 8 ⟨413, 415, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_320 :
    ltS29_boxOk 8 ⟨415, 417, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_321 :
    ltS29_boxOk 8 ⟨417, 419, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_322 :
    ltS29_boxOk 8 ⟨419, 421, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_323 :
    ltS29_boxOk 8 ⟨421, 423, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_324 :
    ltS29_boxOk 8 ⟨423, 425, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_325 :
    ltS29_boxOk 8 ⟨425, 427, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_326 :
    ltS29_boxOk 8 ⟨427, 429, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_327 :
    ltS29_boxOk 8 ⟨429, 431, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_328 :
    ltS29_boxOk 8 ⟨431, 433, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_329 :
    ltS29_boxOk 8 ⟨433, 435, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_330 :
    ltS29_boxOk 8 ⟨435, 437, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_331 :
    ltS29_boxOk 8 ⟨437, 439, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_332 :
    ltS29_boxOk 8 ⟨439, 441, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_333 :
    ltS29_boxOk 8 ⟨441, 443, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_334 :
    ltS29_boxOk 8 ⟨443, 445, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_335 :
    ltS29_boxOk 8 ⟨445, 447, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_336 :
    ltS29_boxOk 8 ⟨447, 449, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_337 :
    ltS29_boxOk 8 ⟨449, 451, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_338 :
    ltS29_boxOk 8 ⟨451, 453, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_339 :
    ltS29_boxOk 8 ⟨453, 455, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_340 :
    ltS29_boxOk 8 ⟨455, 457, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_341 :
    ltS29_boxOk 8 ⟨457, 459, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_342 :
    ltS29_boxOk 8 ⟨459, 461, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_343 :
    ltS29_boxOk 8 ⟨461, 463, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_344 :
    ltS29_boxOk 8 ⟨463, 465, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_345 :
    ltS29_boxOk 8 ⟨465, 467, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_346 :
    ltS29_boxOk 8 ⟨467, 469, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_347 :
    ltS29_boxOk 8 ⟨469, 471, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_348 :
    ltS29_boxOk 8 ⟨471, 473, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_349 :
    ltS29_boxOk 8 ⟨473, 477, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_350 :
    ltS29_boxOk 8 ⟨477, 481, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_351 :
    ltS29_boxOk 8 ⟨481, 485, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_352 :
    ltS29_boxOk 8 ⟨485, 489, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_353 :
    ltS29_boxOk 8 ⟨489, 493, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_354 :
    ltS29_boxOk 8 ⟨493, 497, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_355 :
    ltS29_boxOk 8 ⟨497, 501, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_356 :
    ltS29_boxOk 8 ⟨501, 505, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_357 :
    ltS29_boxOk 8 ⟨505, 509, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_358 :
    ltS29_boxOk 8 ⟨509, 513, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_359 :
    ltS29_boxOk 8 ⟨513, 517, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_360 :
    ltS29_boxOk 8 ⟨517, 521, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_361 :
    ltS29_boxOk 8 ⟨521, 525, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_362 :
    ltS29_boxOk 8 ⟨525, 529, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_363 :
    ltS29_boxOk 8 ⟨529, 533, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_364 :
    ltS29_boxOk 8 ⟨533, 537, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_365 :
    ltS29_boxOk 8 ⟨537, 541, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_366 :
    ltS29_boxOk 8 ⟨541, 545, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_367 :
    ltS29_boxOk 8 ⟨545, 549, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_368 :
    ltS29_boxOk 8 ⟨549, 553, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_369 :
    ltS29_boxOk 8 ⟨553, 557, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_370 :
    ltS29_boxOk 8 ⟨557, 561, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_371 :
    ltS29_boxOk 8 ⟨561, 565, 32, 22, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_372 :
    ltS29_boxOk 8 ⟨565, 569, 32, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_373 :
    ltS29_boxOk 8 ⟨569, 573, 32, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_374 :
    ltS29_boxOk 8 ⟨573, 577, 32, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_375 :
    ltS29_boxOk 8 ⟨577, 581, 32, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_376 :
    ltS29_boxOk 8 ⟨581, 585, 32, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_377 :
    ltS29_boxOk 8 ⟨585, 593, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_378 :
    ltS29_boxOk 8 ⟨593, 601, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_379 :
    ltS29_boxOk 8 ⟨601, 609, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_380 :
    ltS29_boxOk 8 ⟨609, 617, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_381 :
    ltS29_boxOk 8 ⟨617, 625, 32, 21, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_382 :
    ltS29_boxOk 8 ⟨625, 633, 32, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_383 :
    ltS29_boxOk 8 ⟨633, 641, 32, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_384 :
    ltS29_boxOk 8 ⟨641, 649, 32, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_385 :
    ltS29_boxOk 8 ⟨649, 657, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_386 :
    ltS29_boxOk 8 ⟨657, 665, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_387 :
    ltS29_boxOk 8 ⟨665, 673, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_388 :
    ltS29_boxOk 8 ⟨673, 681, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_389 :
    ltS29_boxOk 8 ⟨681, 689, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_390 :
    ltS29_boxOk 8 ⟨689, 697, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_391 :
    ltS29_boxOk 8 ⟨697, 705, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_392 :
    ltS29_boxOk 8 ⟨705, 713, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_393 :
    ltS29_boxOk 8 ⟨713, 721, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_394 :
    ltS29_boxOk 8 ⟨721, 729, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_395 :
    ltS29_boxOk 8 ⟨729, 737, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_396 :
    ltS29_boxOk 8 ⟨737, 745, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_397 :
    ltS29_boxOk 8 ⟨745, 753, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_398 :
    ltS29_boxOk 8 ⟨753, 761, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_399 :
    ltS29_boxOk 8 ⟨761, 769, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_400 :
    ltS29_boxOk 8 ⟨769, 785, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_401 :
    ltS29_boxOk 8 ⟨785, 801, 32, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_402 :
    ltS29_boxOk 8 ⟨801, 817, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_403 :
    ltS29_boxOk 8 ⟨817, 833, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_404 :
    ltS29_boxOk 8 ⟨833, 849, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_405 :
    ltS29_boxOk 8 ⟨849, 865, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_406 :
    ltS29_boxOk 8 ⟨865, 881, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_407 :
    ltS29_boxOk 8 ⟨881, 897, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_408 :
    ltS29_boxOk 8 ⟨897, 913, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_409 :
    ltS29_boxOk 8 ⟨913, 929, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_410 :
    ltS29_boxOk 8 ⟨929, 945, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_411 :
    ltS29_boxOk 8 ⟨945, 961, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_412 :
    ltS29_boxOk 8 ⟨961, 977, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_413 :
    ltS29_boxOk 8 ⟨977, 993, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_414 :
    ltS29_boxOk 8 ⟨993, 1009, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_415 :
    ltS29_boxOk 8 ⟨1009, 1025, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_416 :
    ltS29_boxOk 8 ⟨1025, 1041, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_417 :
    ltS29_boxOk 8 ⟨1041, 1057, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_418 :
    ltS29_boxOk 8 ⟨1057, 1073, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_419 :
    ltS29_boxOk 8 ⟨1073, 1089, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_420 :
    ltS29_boxOk 8 ⟨1089, 1105, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_421 :
    ltS29_boxOk 8 ⟨1105, 1137, 32, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_422 :
    ltS29_boxOk 8 ⟨1137, 1169, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_423 :
    ltS29_boxOk 8 ⟨1169, 1201, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_424 :
    ltS29_boxOk 8 ⟨1201, 1233, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_425 :
    ltS29_boxOk 8 ⟨1233, 1265, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_426 :
    ltS29_boxOk 8 ⟨1265, 1297, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_427 :
    ltS29_boxOk 8 ⟨1297, 1329, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_428 :
    ltS29_boxOk 8 ⟨1329, 1361, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_429 :
    ltS29_boxOk 8 ⟨1361, 1393, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_430 :
    ltS29_boxOk 8 ⟨1393, 1425, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_431 :
    ltS29_boxOk 8 ⟨1425, 1457, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_432 :
    ltS29_boxOk 8 ⟨1457, 1489, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_433 :
    ltS29_boxOk 8 ⟨1489, 1521, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_434 :
    ltS29_boxOk 8 ⟨1521, 1553, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_435 :
    ltS29_boxOk 8 ⟨1553, 1585, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_436 :
    ltS29_boxOk 8 ⟨1585, 1617, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_437 :
    ltS29_boxOk 8 ⟨1617, 1649, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_438 :
    ltS29_boxOk 8 ⟨1649, 1681, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_439 :
    ltS29_boxOk 8 ⟨1681, 1713, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_440 :
    ltS29_boxOk 8 ⟨1713, 1745, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_441 :
    ltS29_boxOk 8 ⟨1745, 1777, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_442 :
    ltS29_boxOk 8 ⟨1777, 1841, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_443 :
    ltS29_boxOk 8 ⟨3682, 3761, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_444 :
    ltS29_boxOk 8 ⟨3761, 3840, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS29_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      8 60 1
      1182 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      8 60 1
      9 1 (ltS29_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_59 <|
  hr
private theorem ltS29_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      8 60 1
      651 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      8 60 1
      1182 128 (ltS29_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_119 <|
  hr
private theorem ltS29_sp8_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      8 60 1
      2781 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      8 60 1
      651 64 (ltS29_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_179 <|
  hr
private theorem ltS29_sp8_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      8 60 1
      1425 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      8 60 1
      2781 256 (ltS29_sp8_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_239 <|
  hr
private theorem ltS29_sp8_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      8 60 1
      391 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      8 60 1
      1425 128 (ltS29_sp8_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_299 <|
  hr
private theorem ltS29_sp8_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      8 60 1
      517 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      8 60 1
      391 32 (ltS29_sp8_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_359 <|
  hr
private theorem ltS29_sp8_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      8 60 1
      1089 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      8 60 1
      517 32 (ltS29_sp8_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_419 <|
  hr
private theorem ltS29_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      8 60 1
      1089 32 ltS29_sp8_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS29_sp8_444 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS29_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS29_m11 ltS29_m11Col ltS29_hsI
      8 60 1
      9 1 ltS29_sp8_boxes = true :=
  ltS29_sp8_ok_s0 <|
  ltS29_sp8_ok_s1 <|
  ltS29_sp8_ok_s2 <|
  ltS29_sp8_ok_s3 <|
  ltS29_sp8_ok_s4 <|
  ltS29_sp8_ok_s5 <|
  ltS29_sp8_ok_s6 <|
  ltS29_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
