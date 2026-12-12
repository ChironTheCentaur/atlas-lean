/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS22Core

/-!
# Single Spin Chunk 3 for `[0.5040, 0.5044] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS22` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS22_sp8_0 :
    ltS22_boxOk 8 ⟨4608, 4609, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_1 :
    ltS22_boxOk 8 ⟨4609, 4610, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_2 :
    ltS22_boxOk 8 ⟨4610, 4611, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_3 :
    ltS22_boxOk 8 ⟨4611, 4612, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_4 :
    ltS22_boxOk 8 ⟨4612, 4613, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_5 :
    ltS22_boxOk 8 ⟨4613, 4614, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_6 :
    ltS22_boxOk 8 ⟨4614, 4615, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_7 :
    ltS22_boxOk 8 ⟨4615, 4616, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_8 :
    ltS22_boxOk 8 ⟨4616, 4617, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_9 :
    ltS22_boxOk 8 ⟨4617, 4618, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_10 :
    ltS22_boxOk 8 ⟨4618, 4619, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_11 :
    ltS22_boxOk 8 ⟨4619, 4620, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_12 :
    ltS22_boxOk 8 ⟨4620, 4621, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_13 :
    ltS22_boxOk 8 ⟨4621, 4622, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_14 :
    ltS22_boxOk 8 ⟨2311, 2312, 256, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_15 :
    ltS22_boxOk 8 ⟨2312, 2313, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_16 :
    ltS22_boxOk 8 ⟨2313, 2314, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_17 :
    ltS22_boxOk 8 ⟨2314, 2315, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_18 :
    ltS22_boxOk 8 ⟨2315, 2316, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_19 :
    ltS22_boxOk 8 ⟨2316, 2317, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_20 :
    ltS22_boxOk 8 ⟨2317, 2318, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_21 :
    ltS22_boxOk 8 ⟨2318, 2319, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_22 :
    ltS22_boxOk 8 ⟨2319, 2320, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_23 :
    ltS22_boxOk 8 ⟨2320, 2321, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_24 :
    ltS22_boxOk 8 ⟨2321, 2322, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_25 :
    ltS22_boxOk 8 ⟨2322, 2323, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_26 :
    ltS22_boxOk 8 ⟨2323, 2324, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_27 :
    ltS22_boxOk 8 ⟨1162, 1163, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_28 :
    ltS22_boxOk 8 ⟨1163, 1164, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_29 :
    ltS22_boxOk 8 ⟨1164, 1165, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_30 :
    ltS22_boxOk 8 ⟨1165, 1166, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_31 :
    ltS22_boxOk 8 ⟨1166, 1167, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_32 :
    ltS22_boxOk 8 ⟨1167, 1168, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_33 :
    ltS22_boxOk 8 ⟨1168, 1169, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_34 :
    ltS22_boxOk 8 ⟨1169, 1170, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_35 :
    ltS22_boxOk 8 ⟨1170, 1171, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_36 :
    ltS22_boxOk 8 ⟨1171, 1172, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_37 :
    ltS22_boxOk 8 ⟨1172, 1173, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_38 :
    ltS22_boxOk 8 ⟨1173, 1174, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_39 :
    ltS22_boxOk 8 ⟨1174, 1175, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_40 :
    ltS22_boxOk 8 ⟨1175, 1176, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_41 :
    ltS22_boxOk 8 ⟨1176, 1177, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_42 :
    ltS22_boxOk 8 ⟨1177, 1178, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_43 :
    ltS22_boxOk 8 ⟨1178, 1179, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_44 :
    ltS22_boxOk 8 ⟨1179, 1180, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_45 :
    ltS22_boxOk 8 ⟨1180, 1181, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_46 :
    ltS22_boxOk 8 ⟨1181, 1182, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_47 :
    ltS22_boxOk 8 ⟨591, 592, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_48 :
    ltS22_boxOk 8 ⟨592, 593, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_49 :
    ltS22_boxOk 8 ⟨593, 594, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_50 :
    ltS22_boxOk 8 ⟨594, 595, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_51 :
    ltS22_boxOk 8 ⟨595, 596, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_52 :
    ltS22_boxOk 8 ⟨596, 597, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_53 :
    ltS22_boxOk 8 ⟨597, 598, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_54 :
    ltS22_boxOk 8 ⟨598, 599, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_55 :
    ltS22_boxOk 8 ⟨599, 600, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_56 :
    ltS22_boxOk 8 ⟨600, 601, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_57 :
    ltS22_boxOk 8 ⟨601, 602, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_58 :
    ltS22_boxOk 8 ⟨602, 603, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_59 :
    ltS22_boxOk 8 ⟨603, 604, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_60 :
    ltS22_boxOk 8 ⟨604, 605, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_61 :
    ltS22_boxOk 8 ⟨605, 606, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_62 :
    ltS22_boxOk 8 ⟨606, 607, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_63 :
    ltS22_boxOk 8 ⟨607, 608, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_64 :
    ltS22_boxOk 8 ⟨608, 609, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_65 :
    ltS22_boxOk 8 ⟨609, 610, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_66 :
    ltS22_boxOk 8 ⟨610, 611, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_67 :
    ltS22_boxOk 8 ⟨611, 612, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_68 :
    ltS22_boxOk 8 ⟨612, 613, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_69 :
    ltS22_boxOk 8 ⟨613, 614, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_70 :
    ltS22_boxOk 8 ⟨614, 615, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_71 :
    ltS22_boxOk 8 ⟨615, 616, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_72 :
    ltS22_boxOk 8 ⟨616, 617, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_73 :
    ltS22_boxOk 8 ⟨617, 618, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_74 :
    ltS22_boxOk 8 ⟨618, 619, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_75 :
    ltS22_boxOk 8 ⟨619, 620, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_76 :
    ltS22_boxOk 8 ⟨620, 621, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_77 :
    ltS22_boxOk 8 ⟨621, 622, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_78 :
    ltS22_boxOk 8 ⟨622, 623, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_79 :
    ltS22_boxOk 8 ⟨623, 624, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_80 :
    ltS22_boxOk 8 ⟨624, 625, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_81 :
    ltS22_boxOk 8 ⟨625, 626, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_82 :
    ltS22_boxOk 8 ⟨626, 627, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_83 :
    ltS22_boxOk 8 ⟨627, 628, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_84 :
    ltS22_boxOk 8 ⟨628, 629, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_85 :
    ltS22_boxOk 8 ⟨629, 630, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_86 :
    ltS22_boxOk 8 ⟨630, 631, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_87 :
    ltS22_boxOk 8 ⟨631, 632, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_88 :
    ltS22_boxOk 8 ⟨632, 633, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_89 :
    ltS22_boxOk 8 ⟨633, 634, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_90 :
    ltS22_boxOk 8 ⟨634, 635, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_91 :
    ltS22_boxOk 8 ⟨635, 636, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_92 :
    ltS22_boxOk 8 ⟨636, 637, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_93 :
    ltS22_boxOk 8 ⟨637, 638, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_94 :
    ltS22_boxOk 8 ⟨638, 639, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_95 :
    ltS22_boxOk 8 ⟨639, 640, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_96 :
    ltS22_boxOk 8 ⟨640, 641, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_97 :
    ltS22_boxOk 8 ⟨641, 642, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_98 :
    ltS22_boxOk 8 ⟨642, 643, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_99 :
    ltS22_boxOk 8 ⟨643, 644, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_100 :
    ltS22_boxOk 8 ⟨644, 645, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_101 :
    ltS22_boxOk 8 ⟨645, 646, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_102 :
    ltS22_boxOk 8 ⟨646, 647, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_103 :
    ltS22_boxOk 8 ⟨647, 648, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_104 :
    ltS22_boxOk 8 ⟨648, 649, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_105 :
    ltS22_boxOk 8 ⟨649, 650, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_106 :
    ltS22_boxOk 8 ⟨650, 651, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_107 :
    ltS22_boxOk 8 ⟨651, 652, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_108 :
    ltS22_boxOk 8 ⟨652, 653, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_109 :
    ltS22_boxOk 8 ⟨653, 654, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_110 :
    ltS22_boxOk 8 ⟨654, 655, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_111 :
    ltS22_boxOk 8 ⟨655, 656, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_112 :
    ltS22_boxOk 8 ⟨656, 657, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_113 :
    ltS22_boxOk 8 ⟨657, 658, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_114 :
    ltS22_boxOk 8 ⟨658, 659, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_115 :
    ltS22_boxOk 8 ⟨659, 660, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_116 :
    ltS22_boxOk 8 ⟨660, 661, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_117 :
    ltS22_boxOk 8 ⟨661, 662, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_118 :
    ltS22_boxOk 8 ⟨662, 663, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_119 :
    ltS22_boxOk 8 ⟨663, 664, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_120 :
    ltS22_boxOk 8 ⟨664, 665, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_121 :
    ltS22_boxOk 8 ⟨665, 666, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_122 :
    ltS22_boxOk 8 ⟨666, 667, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_123 :
    ltS22_boxOk 8 ⟨667, 668, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_124 :
    ltS22_boxOk 8 ⟨668, 669, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_125 :
    ltS22_boxOk 8 ⟨669, 670, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_126 :
    ltS22_boxOk 8 ⟨670, 671, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_127 :
    ltS22_boxOk 8 ⟨671, 672, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_128 :
    ltS22_boxOk 8 ⟨672, 673, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_129 :
    ltS22_boxOk 8 ⟨673, 674, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_130 :
    ltS22_boxOk 8 ⟨674, 675, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_131 :
    ltS22_boxOk 8 ⟨675, 676, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_132 :
    ltS22_boxOk 8 ⟨676, 677, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_133 :
    ltS22_boxOk 8 ⟨677, 678, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_134 :
    ltS22_boxOk 8 ⟨678, 679, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_135 :
    ltS22_boxOk 8 ⟨679, 680, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_136 :
    ltS22_boxOk 8 ⟨680, 681, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_137 :
    ltS22_boxOk 8 ⟨1362, 1363, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_138 :
    ltS22_boxOk 8 ⟨1363, 1364, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_139 :
    ltS22_boxOk 8 ⟨1364, 1365, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_140 :
    ltS22_boxOk 8 ⟨1365, 1366, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_141 :
    ltS22_boxOk 8 ⟨1366, 1367, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_142 :
    ltS22_boxOk 8 ⟨1367, 1368, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_143 :
    ltS22_boxOk 8 ⟨1368, 1369, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_144 :
    ltS22_boxOk 8 ⟨1369, 1370, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_145 :
    ltS22_boxOk 8 ⟨1370, 1371, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_146 :
    ltS22_boxOk 8 ⟨1371, 1372, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_147 :
    ltS22_boxOk 8 ⟨1372, 1373, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_148 :
    ltS22_boxOk 8 ⟨1373, 1374, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_149 :
    ltS22_boxOk 8 ⟨1374, 1375, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_150 :
    ltS22_boxOk 8 ⟨1375, 1376, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_151 :
    ltS22_boxOk 8 ⟨1376, 1377, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_152 :
    ltS22_boxOk 8 ⟨1377, 1378, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_153 :
    ltS22_boxOk 8 ⟨1378, 1379, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_154 :
    ltS22_boxOk 8 ⟨1379, 1380, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_155 :
    ltS22_boxOk 8 ⟨1380, 1381, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_156 :
    ltS22_boxOk 8 ⟨1381, 1382, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_157 :
    ltS22_boxOk 8 ⟨1382, 1383, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_158 :
    ltS22_boxOk 8 ⟨1383, 1384, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_159 :
    ltS22_boxOk 8 ⟨1384, 1385, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_160 :
    ltS22_boxOk 8 ⟨1385, 1386, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_161 :
    ltS22_boxOk 8 ⟨1386, 1387, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_162 :
    ltS22_boxOk 8 ⟨1387, 1388, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_163 :
    ltS22_boxOk 8 ⟨1388, 1389, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_164 :
    ltS22_boxOk 8 ⟨1389, 1390, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_165 :
    ltS22_boxOk 8 ⟨1390, 1391, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_166 :
    ltS22_boxOk 8 ⟨1391, 1392, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_167 :
    ltS22_boxOk 8 ⟨1392, 1393, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_168 :
    ltS22_boxOk 8 ⟨1393, 1394, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_169 :
    ltS22_boxOk 8 ⟨1394, 1395, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_170 :
    ltS22_boxOk 8 ⟨1395, 1396, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_171 :
    ltS22_boxOk 8 ⟨1396, 1397, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_172 :
    ltS22_boxOk 8 ⟨1397, 1398, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_173 :
    ltS22_boxOk 8 ⟨1398, 1399, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_174 :
    ltS22_boxOk 8 ⟨1399, 1400, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_175 :
    ltS22_boxOk 8 ⟨1400, 1401, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_176 :
    ltS22_boxOk 8 ⟨1401, 1402, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_177 :
    ltS22_boxOk 8 ⟨1402, 1403, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_178 :
    ltS22_boxOk 8 ⟨1403, 1404, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_179 :
    ltS22_boxOk 8 ⟨1404, 1405, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_180 :
    ltS22_boxOk 8 ⟨1405, 1406, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_181 :
    ltS22_boxOk 8 ⟨1406, 1407, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_182 :
    ltS22_boxOk 8 ⟨1407, 1408, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_183 :
    ltS22_boxOk 8 ⟨1408, 1409, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_184 :
    ltS22_boxOk 8 ⟨1409, 1410, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_185 :
    ltS22_boxOk 8 ⟨1410, 1411, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_186 :
    ltS22_boxOk 8 ⟨1411, 1412, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_187 :
    ltS22_boxOk 8 ⟨1412, 1413, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_188 :
    ltS22_boxOk 8 ⟨1413, 1414, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_189 :
    ltS22_boxOk 8 ⟨1414, 1415, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_190 :
    ltS22_boxOk 8 ⟨1415, 1416, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_191 :
    ltS22_boxOk 8 ⟨1416, 1417, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_192 :
    ltS22_boxOk 8 ⟨1417, 1418, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_193 :
    ltS22_boxOk 8 ⟨1418, 1419, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_194 :
    ltS22_boxOk 8 ⟨1419, 1420, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_195 :
    ltS22_boxOk 8 ⟨1420, 1421, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_196 :
    ltS22_boxOk 8 ⟨1421, 1422, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_197 :
    ltS22_boxOk 8 ⟨1422, 1423, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_198 :
    ltS22_boxOk 8 ⟨1423, 1424, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_199 :
    ltS22_boxOk 8 ⟨1424, 1425, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_200 :
    ltS22_boxOk 8 ⟨1425, 1426, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_201 :
    ltS22_boxOk 8 ⟨1426, 1427, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_202 :
    ltS22_boxOk 8 ⟨1427, 1428, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_203 :
    ltS22_boxOk 8 ⟨1428, 1429, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_204 :
    ltS22_boxOk 8 ⟨1429, 1430, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_205 :
    ltS22_boxOk 8 ⟨1430, 1431, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_206 :
    ltS22_boxOk 8 ⟨1431, 1432, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_207 :
    ltS22_boxOk 8 ⟨1432, 1433, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_208 :
    ltS22_boxOk 8 ⟨1433, 1434, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_209 :
    ltS22_boxOk 8 ⟨1434, 1435, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_210 :
    ltS22_boxOk 8 ⟨1435, 1437, 128, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_211 :
    ltS22_boxOk 8 ⟨1437, 1439, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_212 :
    ltS22_boxOk 8 ⟨1439, 1441, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_213 :
    ltS22_boxOk 8 ⟨1441, 1443, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_214 :
    ltS22_boxOk 8 ⟨1443, 1445, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_215 :
    ltS22_boxOk 8 ⟨1445, 1447, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_216 :
    ltS22_boxOk 8 ⟨1447, 1449, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_217 :
    ltS22_boxOk 8 ⟨1449, 1451, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_218 :
    ltS22_boxOk 8 ⟨1451, 1453, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_219 :
    ltS22_boxOk 8 ⟨1453, 1455, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_220 :
    ltS22_boxOk 8 ⟨1455, 1457, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_221 :
    ltS22_boxOk 8 ⟨1457, 1459, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_222 :
    ltS22_boxOk 8 ⟨1459, 1461, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_223 :
    ltS22_boxOk 8 ⟨1461, 1463, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_224 :
    ltS22_boxOk 8 ⟨1463, 1465, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_225 :
    ltS22_boxOk 8 ⟨1465, 1467, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_226 :
    ltS22_boxOk 8 ⟨1467, 1469, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_227 :
    ltS22_boxOk 8 ⟨1469, 1471, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_228 :
    ltS22_boxOk 8 ⟨1471, 1473, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_229 :
    ltS22_boxOk 8 ⟨1473, 1475, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_230 :
    ltS22_boxOk 8 ⟨1475, 1477, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_231 :
    ltS22_boxOk 8 ⟨1477, 1479, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_232 :
    ltS22_boxOk 8 ⟨1479, 1481, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_233 :
    ltS22_boxOk 8 ⟨1481, 1483, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_234 :
    ltS22_boxOk 8 ⟨1483, 1485, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_235 :
    ltS22_boxOk 8 ⟨1485, 1487, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_236 :
    ltS22_boxOk 8 ⟨1487, 1489, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_237 :
    ltS22_boxOk 8 ⟨1489, 1491, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_238 :
    ltS22_boxOk 8 ⟨1491, 1493, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_239 :
    ltS22_boxOk 8 ⟨1493, 1495, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_240 :
    ltS22_boxOk 8 ⟨1495, 1499, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_241 :
    ltS22_boxOk 8 ⟨1499, 1503, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_242 :
    ltS22_boxOk 8 ⟨1503, 1507, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_243 :
    ltS22_boxOk 8 ⟨1507, 1511, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_244 :
    ltS22_boxOk 8 ⟨1511, 1515, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_245 :
    ltS22_boxOk 8 ⟨1515, 1519, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_246 :
    ltS22_boxOk 8 ⟨1519, 1523, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_247 :
    ltS22_boxOk 8 ⟨1523, 1527, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_248 :
    ltS22_boxOk 8 ⟨1527, 1531, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_249 :
    ltS22_boxOk 8 ⟨1531, 1535, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_250 :
    ltS22_boxOk 8 ⟨1535, 1539, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_251 :
    ltS22_boxOk 8 ⟨1539, 1543, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_252 :
    ltS22_boxOk 8 ⟨1543, 1547, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_253 :
    ltS22_boxOk 8 ⟨1547, 1551, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_254 :
    ltS22_boxOk 8 ⟨1551, 1555, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_255 :
    ltS22_boxOk 8 ⟨1555, 1559, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_256 :
    ltS22_boxOk 8 ⟨1559, 1563, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_257 :
    ltS22_boxOk 8 ⟨1563, 1567, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_258 :
    ltS22_boxOk 8 ⟨1567, 1571, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_259 :
    ltS22_boxOk 8 ⟨1571, 1575, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_260 :
    ltS22_boxOk 8 ⟨1575, 1579, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_261 :
    ltS22_boxOk 8 ⟨1579, 1583, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_262 :
    ltS22_boxOk 8 ⟨1583, 1587, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_263 :
    ltS22_boxOk 8 ⟨1587, 1591, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_264 :
    ltS22_boxOk 8 ⟨1591, 1595, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_265 :
    ltS22_boxOk 8 ⟨1595, 1599, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_266 :
    ltS22_boxOk 8 ⟨1599, 1603, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_267 :
    ltS22_boxOk 8 ⟨1603, 1607, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_268 :
    ltS22_boxOk 8 ⟨1607, 1611, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_269 :
    ltS22_boxOk 8 ⟨1611, 1615, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_270 :
    ltS22_boxOk 8 ⟨1615, 1619, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_271 :
    ltS22_boxOk 8 ⟨1619, 1623, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_272 :
    ltS22_boxOk 8 ⟨1623, 1627, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_273 :
    ltS22_boxOk 8 ⟨1627, 1635, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_274 :
    ltS22_boxOk 8 ⟨1635, 1643, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_275 :
    ltS22_boxOk 8 ⟨1643, 1651, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_276 :
    ltS22_boxOk 8 ⟨1651, 1659, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_277 :
    ltS22_boxOk 8 ⟨1659, 1667, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_278 :
    ltS22_boxOk 8 ⟨1667, 1675, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_279 :
    ltS22_boxOk 8 ⟨1675, 1683, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_280 :
    ltS22_boxOk 8 ⟨1683, 1691, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_281 :
    ltS22_boxOk 8 ⟨1691, 1699, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_282 :
    ltS22_boxOk 8 ⟨1699, 1707, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_283 :
    ltS22_boxOk 8 ⟨1707, 1715, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_284 :
    ltS22_boxOk 8 ⟨1715, 1723, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_285 :
    ltS22_boxOk 8 ⟨1723, 1731, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_286 :
    ltS22_boxOk 8 ⟨1731, 1739, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_287 :
    ltS22_boxOk 8 ⟨1739, 1747, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_288 :
    ltS22_boxOk 8 ⟨1747, 1755, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_289 :
    ltS22_boxOk 8 ⟨1755, 1763, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_290 :
    ltS22_boxOk 8 ⟨1763, 1771, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_291 :
    ltS22_boxOk 8 ⟨1771, 1779, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_292 :
    ltS22_boxOk 8 ⟨1779, 1787, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_293 :
    ltS22_boxOk 8 ⟨1787, 1795, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_294 :
    ltS22_boxOk 8 ⟨1795, 1803, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_295 :
    ltS22_boxOk 8 ⟨1803, 1811, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_296 :
    ltS22_boxOk 8 ⟨1811, 1819, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_297 :
    ltS22_boxOk 8 ⟨1819, 1827, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_298 :
    ltS22_boxOk 8 ⟨1827, 1835, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_299 :
    ltS22_boxOk 8 ⟨1835, 1843, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_300 :
    ltS22_boxOk 8 ⟨1843, 1851, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_301 :
    ltS22_boxOk 8 ⟨1851, 1859, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_302 :
    ltS22_boxOk 8 ⟨1859, 1867, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_303 :
    ltS22_boxOk 8 ⟨1867, 1875, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_304 :
    ltS22_boxOk 8 ⟨1875, 1883, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_305 :
    ltS22_boxOk 8 ⟨1883, 1891, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_306 :
    ltS22_boxOk 8 ⟨1891, 1907, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_307 :
    ltS22_boxOk 8 ⟨1907, 1923, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_308 :
    ltS22_boxOk 8 ⟨1923, 1939, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_309 :
    ltS22_boxOk 8 ⟨1939, 1955, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_310 :
    ltS22_boxOk 8 ⟨1955, 1971, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_311 :
    ltS22_boxOk 8 ⟨1971, 1987, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_312 :
    ltS22_boxOk 8 ⟨1987, 2003, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_313 :
    ltS22_boxOk 8 ⟨2003, 2019, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_314 :
    ltS22_boxOk 8 ⟨2019, 2035, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_315 :
    ltS22_boxOk 8 ⟨2035, 2051, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_316 :
    ltS22_boxOk 8 ⟨2051, 2067, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_317 :
    ltS22_boxOk 8 ⟨2067, 2083, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_318 :
    ltS22_boxOk 8 ⟨2083, 2099, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_319 :
    ltS22_boxOk 8 ⟨2099, 2115, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_320 :
    ltS22_boxOk 8 ⟨2115, 2131, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_321 :
    ltS22_boxOk 8 ⟨2131, 2147, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_322 :
    ltS22_boxOk 8 ⟨2147, 2163, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_323 :
    ltS22_boxOk 8 ⟨2163, 2179, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_324 :
    ltS22_boxOk 8 ⟨2179, 2195, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_325 :
    ltS22_boxOk 8 ⟨2195, 2211, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_326 :
    ltS22_boxOk 8 ⟨2211, 2227, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_327 :
    ltS22_boxOk 8 ⟨2227, 2243, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_328 :
    ltS22_boxOk 8 ⟨2243, 2259, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_329 :
    ltS22_boxOk 8 ⟨2259, 2275, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_330 :
    ltS22_boxOk 8 ⟨2275, 2291, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_331 :
    ltS22_boxOk 8 ⟨2291, 2307, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_332 :
    ltS22_boxOk 8 ⟨2307, 2323, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_333 :
    ltS22_boxOk 8 ⟨2323, 2339, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_334 :
    ltS22_boxOk 8 ⟨2339, 2371, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_335 :
    ltS22_boxOk 8 ⟨2371, 2403, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_336 :
    ltS22_boxOk 8 ⟨2403, 2435, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_337 :
    ltS22_boxOk 8 ⟨2435, 2467, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_338 :
    ltS22_boxOk 8 ⟨2467, 2499, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_339 :
    ltS22_boxOk 8 ⟨2499, 2531, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_340 :
    ltS22_boxOk 8 ⟨2531, 2563, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_341 :
    ltS22_boxOk 8 ⟨2563, 2595, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_342 :
    ltS22_boxOk 8 ⟨2595, 2627, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_343 :
    ltS22_boxOk 8 ⟨2627, 2659, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_344 :
    ltS22_boxOk 8 ⟨2659, 2691, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_345 :
    ltS22_boxOk 8 ⟨2691, 2723, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_346 :
    ltS22_boxOk 8 ⟨2723, 2755, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_347 :
    ltS22_boxOk 8 ⟨2755, 2787, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_348 :
    ltS22_boxOk 8 ⟨2787, 2819, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_349 :
    ltS22_boxOk 8 ⟨2819, 2851, 128, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_350 :
    ltS22_boxOk 8 ⟨2851, 2883, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_351 :
    ltS22_boxOk 8 ⟨2883, 2915, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_352 :
    ltS22_boxOk 8 ⟨2915, 2947, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_353 :
    ltS22_boxOk 8 ⟨2947, 2979, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_354 :
    ltS22_boxOk 8 ⟨2979, 3011, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_355 :
    ltS22_boxOk 8 ⟨3011, 3043, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_356 :
    ltS22_boxOk 8 ⟨3043, 3075, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_357 :
    ltS22_boxOk 8 ⟨3075, 3139, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_358 :
    ltS22_boxOk 8 ⟨3139, 3203, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_359 :
    ltS22_boxOk 8 ⟨3203, 3267, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_360 :
    ltS22_boxOk 8 ⟨3267, 3331, 128, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_361 :
    ltS22_boxOk 8 ⟨3331, 3395, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_362 :
    ltS22_boxOk 8 ⟨3395, 3459, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_363 :
    ltS22_boxOk 8 ⟨3459, 3523, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_364 :
    ltS22_boxOk 8 ⟨3523, 3587, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_365 :
    ltS22_boxOk 8 ⟨3587, 3651, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_366 :
    ltS22_boxOk 8 ⟨3651, 3715, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_367 :
    ltS22_boxOk 8 ⟨3715, 3779, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_368 :
    ltS22_boxOk 8 ⟨3779, 3843, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_369 :
    ltS22_boxOk 8 ⟨3843, 3907, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_370 :
    ltS22_boxOk 8 ⟨3907, 3971, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_371 :
    ltS22_boxOk 8 ⟨3971, 4035, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_372 :
    ltS22_boxOk 8 ⟨4035, 4099, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_373 :
    ltS22_boxOk 8 ⟨4099, 4163, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_374 :
    ltS22_boxOk 8 ⟨4163, 4227, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_375 :
    ltS22_boxOk 8 ⟨4227, 4291, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_376 :
    ltS22_boxOk 8 ⟨4291, 4355, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_377 :
    ltS22_boxOk 8 ⟨4355, 4419, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_378 :
    ltS22_boxOk 8 ⟨4419, 4547, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_379 :
    ltS22_boxOk 8 ⟨4547, 4675, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_380 :
    ltS22_boxOk 8 ⟨4675, 4803, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_381 :
    ltS22_boxOk 8 ⟨4803, 4931, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_382 :
    ltS22_boxOk 8 ⟨4931, 5059, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_383 :
    ltS22_boxOk 8 ⟨5059, 5187, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_384 :
    ltS22_boxOk 8 ⟨5187, 5315, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_385 :
    ltS22_boxOk 8 ⟨5315, 5443, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_386 :
    ltS22_boxOk 8 ⟨5443, 5571, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_387 :
    ltS22_boxOk 8 ⟨5571, 5699, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_388 :
    ltS22_boxOk 8 ⟨5699, 5827, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_389 :
    ltS22_boxOk 8 ⟨5827, 5955, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_390 :
    ltS22_boxOk 8 ⟨5955, 6083, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_391 :
    ltS22_boxOk 8 ⟨6083, 6211, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_392 :
    ltS22_boxOk 8 ⟨6211, 6339, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_393 :
    ltS22_boxOk 8 ⟨6339, 6467, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_394 :
    ltS22_boxOk 8 ⟨6467, 6595, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_395 :
    ltS22_boxOk 8 ⟨6595, 6723, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_396 :
    ltS22_boxOk 8 ⟨6723, 6851, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_397 :
    ltS22_boxOk 8 ⟨6851, 6979, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_398 :
    ltS22_boxOk 8 ⟨6979, 7107, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_399 :
    ltS22_boxOk 8 ⟨7107, 7363, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_400 :
    ltS22_boxOk 8 ⟨14726, 15043, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_401 :
    ltS22_boxOk 8 ⟨15043, 15360, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      8 60 1
      604 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      8 60 1
      9 1 (ltS22_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_59 <|
  hr
private theorem ltS22_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      8 60 1
      664 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      8 60 1
      604 64 (ltS22_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_119 <|
  hr
private theorem ltS22_sp8_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      8 60 1
      1405 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      8 60 1
      664 64 (ltS22_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_179 <|
  hr
private theorem ltS22_sp8_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      8 60 1
      1495 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      8 60 1
      1405 128 (ltS22_sp8_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_239 <|
  hr
private theorem ltS22_sp8_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      8 60 1
      1843 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      8 60 1
      1495 128 (ltS22_sp8_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_299 <|
  hr
private theorem ltS22_sp8_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      8 60 1
      3267 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      8 60 1
      1843 128 (ltS22_sp8_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_359 <|
  hr
private theorem ltS22_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      8 60 1
      3267 128 ltS22_sp8_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp8_401 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS22_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      8 60 1
      9 1 ltS22_sp8_boxes = true :=
  ltS22_sp8_ok_s0 <|
  ltS22_sp8_ok_s1 <|
  ltS22_sp8_ok_s2 <|
  ltS22_sp8_ok_s3 <|
  ltS22_sp8_ok_s4 <|
  ltS22_sp8_ok_s5 <|
  ltS22_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
