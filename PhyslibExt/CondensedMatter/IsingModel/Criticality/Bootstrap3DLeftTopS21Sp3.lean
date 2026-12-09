/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS21Core

/-!
# Single Spin Chunk 3 for `[0.5035, 0.5040] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS21` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS21_sp8_0 :
    ltS21_boxOk 8 ⟨4608, 4609, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_1 :
    ltS21_boxOk 8 ⟨4609, 4610, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_2 :
    ltS21_boxOk 8 ⟨4610, 4611, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_3 :
    ltS21_boxOk 8 ⟨4611, 4612, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_4 :
    ltS21_boxOk 8 ⟨4612, 4613, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_5 :
    ltS21_boxOk 8 ⟨4613, 4614, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_6 :
    ltS21_boxOk 8 ⟨4614, 4615, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_7 :
    ltS21_boxOk 8 ⟨4615, 4616, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_8 :
    ltS21_boxOk 8 ⟨4616, 4617, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_9 :
    ltS21_boxOk 8 ⟨4617, 4618, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_10 :
    ltS21_boxOk 8 ⟨4618, 4619, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_11 :
    ltS21_boxOk 8 ⟨4619, 4620, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_12 :
    ltS21_boxOk 8 ⟨4620, 4621, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_13 :
    ltS21_boxOk 8 ⟨4621, 4622, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_14 :
    ltS21_boxOk 8 ⟨2311, 2312, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_15 :
    ltS21_boxOk 8 ⟨2312, 2313, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_16 :
    ltS21_boxOk 8 ⟨2313, 2314, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_17 :
    ltS21_boxOk 8 ⟨2314, 2315, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_18 :
    ltS21_boxOk 8 ⟨2315, 2316, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_19 :
    ltS21_boxOk 8 ⟨2316, 2317, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_20 :
    ltS21_boxOk 8 ⟨2317, 2318, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_21 :
    ltS21_boxOk 8 ⟨2318, 2319, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_22 :
    ltS21_boxOk 8 ⟨2319, 2320, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_23 :
    ltS21_boxOk 8 ⟨2320, 2321, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_24 :
    ltS21_boxOk 8 ⟨2321, 2322, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_25 :
    ltS21_boxOk 8 ⟨2322, 2323, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_26 :
    ltS21_boxOk 8 ⟨2323, 2324, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_27 :
    ltS21_boxOk 8 ⟨1162, 1163, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_28 :
    ltS21_boxOk 8 ⟨1163, 1164, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_29 :
    ltS21_boxOk 8 ⟨1164, 1165, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_30 :
    ltS21_boxOk 8 ⟨1165, 1166, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_31 :
    ltS21_boxOk 8 ⟨1166, 1167, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_32 :
    ltS21_boxOk 8 ⟨1167, 1168, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_33 :
    ltS21_boxOk 8 ⟨1168, 1169, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_34 :
    ltS21_boxOk 8 ⟨1169, 1170, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_35 :
    ltS21_boxOk 8 ⟨1170, 1171, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_36 :
    ltS21_boxOk 8 ⟨1171, 1172, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_37 :
    ltS21_boxOk 8 ⟨1172, 1173, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_38 :
    ltS21_boxOk 8 ⟨1173, 1174, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_39 :
    ltS21_boxOk 8 ⟨1174, 1175, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_40 :
    ltS21_boxOk 8 ⟨1175, 1176, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_41 :
    ltS21_boxOk 8 ⟨1176, 1177, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_42 :
    ltS21_boxOk 8 ⟨1177, 1178, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_43 :
    ltS21_boxOk 8 ⟨1178, 1179, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_44 :
    ltS21_boxOk 8 ⟨1179, 1180, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_45 :
    ltS21_boxOk 8 ⟨1180, 1181, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_46 :
    ltS21_boxOk 8 ⟨1181, 1182, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_47 :
    ltS21_boxOk 8 ⟨591, 592, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_48 :
    ltS21_boxOk 8 ⟨592, 593, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_49 :
    ltS21_boxOk 8 ⟨593, 594, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_50 :
    ltS21_boxOk 8 ⟨594, 595, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_51 :
    ltS21_boxOk 8 ⟨595, 596, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_52 :
    ltS21_boxOk 8 ⟨596, 597, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_53 :
    ltS21_boxOk 8 ⟨597, 598, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_54 :
    ltS21_boxOk 8 ⟨598, 599, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_55 :
    ltS21_boxOk 8 ⟨599, 600, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_56 :
    ltS21_boxOk 8 ⟨600, 601, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_57 :
    ltS21_boxOk 8 ⟨601, 602, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_58 :
    ltS21_boxOk 8 ⟨602, 603, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_59 :
    ltS21_boxOk 8 ⟨603, 604, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_60 :
    ltS21_boxOk 8 ⟨604, 605, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_61 :
    ltS21_boxOk 8 ⟨605, 606, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_62 :
    ltS21_boxOk 8 ⟨606, 607, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_63 :
    ltS21_boxOk 8 ⟨607, 608, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_64 :
    ltS21_boxOk 8 ⟨608, 609, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_65 :
    ltS21_boxOk 8 ⟨609, 610, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_66 :
    ltS21_boxOk 8 ⟨610, 611, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_67 :
    ltS21_boxOk 8 ⟨611, 612, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_68 :
    ltS21_boxOk 8 ⟨612, 613, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_69 :
    ltS21_boxOk 8 ⟨613, 614, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_70 :
    ltS21_boxOk 8 ⟨614, 615, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_71 :
    ltS21_boxOk 8 ⟨615, 616, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_72 :
    ltS21_boxOk 8 ⟨616, 617, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_73 :
    ltS21_boxOk 8 ⟨617, 618, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_74 :
    ltS21_boxOk 8 ⟨618, 619, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_75 :
    ltS21_boxOk 8 ⟨619, 620, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_76 :
    ltS21_boxOk 8 ⟨620, 621, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_77 :
    ltS21_boxOk 8 ⟨621, 622, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_78 :
    ltS21_boxOk 8 ⟨622, 623, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_79 :
    ltS21_boxOk 8 ⟨623, 624, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_80 :
    ltS21_boxOk 8 ⟨624, 625, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_81 :
    ltS21_boxOk 8 ⟨625, 626, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_82 :
    ltS21_boxOk 8 ⟨626, 627, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_83 :
    ltS21_boxOk 8 ⟨627, 628, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_84 :
    ltS21_boxOk 8 ⟨628, 629, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_85 :
    ltS21_boxOk 8 ⟨629, 630, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_86 :
    ltS21_boxOk 8 ⟨630, 631, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_87 :
    ltS21_boxOk 8 ⟨631, 632, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_88 :
    ltS21_boxOk 8 ⟨632, 633, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_89 :
    ltS21_boxOk 8 ⟨633, 634, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_90 :
    ltS21_boxOk 8 ⟨634, 635, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_91 :
    ltS21_boxOk 8 ⟨635, 636, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_92 :
    ltS21_boxOk 8 ⟨636, 637, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_93 :
    ltS21_boxOk 8 ⟨637, 638, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_94 :
    ltS21_boxOk 8 ⟨638, 639, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_95 :
    ltS21_boxOk 8 ⟨639, 640, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_96 :
    ltS21_boxOk 8 ⟨640, 641, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_97 :
    ltS21_boxOk 8 ⟨641, 642, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_98 :
    ltS21_boxOk 8 ⟨642, 643, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_99 :
    ltS21_boxOk 8 ⟨643, 644, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_100 :
    ltS21_boxOk 8 ⟨644, 645, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_101 :
    ltS21_boxOk 8 ⟨645, 646, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_102 :
    ltS21_boxOk 8 ⟨646, 647, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_103 :
    ltS21_boxOk 8 ⟨647, 648, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_104 :
    ltS21_boxOk 8 ⟨648, 649, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_105 :
    ltS21_boxOk 8 ⟨649, 650, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_106 :
    ltS21_boxOk 8 ⟨650, 651, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_107 :
    ltS21_boxOk 8 ⟨651, 652, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_108 :
    ltS21_boxOk 8 ⟨652, 653, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_109 :
    ltS21_boxOk 8 ⟨653, 654, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_110 :
    ltS21_boxOk 8 ⟨654, 655, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_111 :
    ltS21_boxOk 8 ⟨655, 656, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_112 :
    ltS21_boxOk 8 ⟨656, 657, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_113 :
    ltS21_boxOk 8 ⟨657, 658, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_114 :
    ltS21_boxOk 8 ⟨658, 659, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_115 :
    ltS21_boxOk 8 ⟨659, 660, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_116 :
    ltS21_boxOk 8 ⟨660, 661, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_117 :
    ltS21_boxOk 8 ⟨661, 662, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_118 :
    ltS21_boxOk 8 ⟨662, 663, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_119 :
    ltS21_boxOk 8 ⟨663, 664, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_120 :
    ltS21_boxOk 8 ⟨664, 665, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_121 :
    ltS21_boxOk 8 ⟨665, 666, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_122 :
    ltS21_boxOk 8 ⟨666, 667, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_123 :
    ltS21_boxOk 8 ⟨667, 668, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_124 :
    ltS21_boxOk 8 ⟨668, 669, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_125 :
    ltS21_boxOk 8 ⟨669, 670, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_126 :
    ltS21_boxOk 8 ⟨670, 671, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_127 :
    ltS21_boxOk 8 ⟨671, 672, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_128 :
    ltS21_boxOk 8 ⟨672, 673, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_129 :
    ltS21_boxOk 8 ⟨673, 674, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_130 :
    ltS21_boxOk 8 ⟨674, 675, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_131 :
    ltS21_boxOk 8 ⟨675, 676, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_132 :
    ltS21_boxOk 8 ⟨676, 677, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_133 :
    ltS21_boxOk 8 ⟨677, 678, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_134 :
    ltS21_boxOk 8 ⟨678, 679, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_135 :
    ltS21_boxOk 8 ⟨679, 680, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_136 :
    ltS21_boxOk 8 ⟨680, 681, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_137 :
    ltS21_boxOk 8 ⟨681, 682, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_138 :
    ltS21_boxOk 8 ⟨1364, 1365, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_139 :
    ltS21_boxOk 8 ⟨1365, 1366, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_140 :
    ltS21_boxOk 8 ⟨1366, 1367, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_141 :
    ltS21_boxOk 8 ⟨1367, 1368, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_142 :
    ltS21_boxOk 8 ⟨1368, 1369, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_143 :
    ltS21_boxOk 8 ⟨1369, 1370, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_144 :
    ltS21_boxOk 8 ⟨1370, 1371, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_145 :
    ltS21_boxOk 8 ⟨1371, 1372, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_146 :
    ltS21_boxOk 8 ⟨1372, 1373, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_147 :
    ltS21_boxOk 8 ⟨1373, 1374, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_148 :
    ltS21_boxOk 8 ⟨1374, 1375, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_149 :
    ltS21_boxOk 8 ⟨1375, 1376, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_150 :
    ltS21_boxOk 8 ⟨1376, 1377, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_151 :
    ltS21_boxOk 8 ⟨1377, 1378, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_152 :
    ltS21_boxOk 8 ⟨1378, 1379, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_153 :
    ltS21_boxOk 8 ⟨1379, 1380, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_154 :
    ltS21_boxOk 8 ⟨1380, 1381, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_155 :
    ltS21_boxOk 8 ⟨1381, 1382, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_156 :
    ltS21_boxOk 8 ⟨1382, 1383, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_157 :
    ltS21_boxOk 8 ⟨1383, 1384, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_158 :
    ltS21_boxOk 8 ⟨1384, 1385, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_159 :
    ltS21_boxOk 8 ⟨1385, 1386, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_160 :
    ltS21_boxOk 8 ⟨1386, 1387, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_161 :
    ltS21_boxOk 8 ⟨1387, 1388, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_162 :
    ltS21_boxOk 8 ⟨1388, 1389, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_163 :
    ltS21_boxOk 8 ⟨1389, 1390, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_164 :
    ltS21_boxOk 8 ⟨1390, 1391, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_165 :
    ltS21_boxOk 8 ⟨1391, 1392, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_166 :
    ltS21_boxOk 8 ⟨1392, 1393, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_167 :
    ltS21_boxOk 8 ⟨1393, 1394, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_168 :
    ltS21_boxOk 8 ⟨1394, 1395, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_169 :
    ltS21_boxOk 8 ⟨1395, 1396, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_170 :
    ltS21_boxOk 8 ⟨1396, 1397, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_171 :
    ltS21_boxOk 8 ⟨1397, 1398, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_172 :
    ltS21_boxOk 8 ⟨1398, 1399, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_173 :
    ltS21_boxOk 8 ⟨1399, 1400, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_174 :
    ltS21_boxOk 8 ⟨1400, 1401, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_175 :
    ltS21_boxOk 8 ⟨1401, 1402, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_176 :
    ltS21_boxOk 8 ⟨1402, 1403, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_177 :
    ltS21_boxOk 8 ⟨1403, 1404, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_178 :
    ltS21_boxOk 8 ⟨1404, 1405, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_179 :
    ltS21_boxOk 8 ⟨1405, 1406, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_180 :
    ltS21_boxOk 8 ⟨1406, 1407, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_181 :
    ltS21_boxOk 8 ⟨1407, 1408, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_182 :
    ltS21_boxOk 8 ⟨1408, 1409, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_183 :
    ltS21_boxOk 8 ⟨1409, 1410, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_184 :
    ltS21_boxOk 8 ⟨1410, 1411, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_185 :
    ltS21_boxOk 8 ⟨1411, 1412, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_186 :
    ltS21_boxOk 8 ⟨1412, 1413, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_187 :
    ltS21_boxOk 8 ⟨1413, 1414, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_188 :
    ltS21_boxOk 8 ⟨1414, 1415, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_189 :
    ltS21_boxOk 8 ⟨1415, 1416, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_190 :
    ltS21_boxOk 8 ⟨1416, 1417, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_191 :
    ltS21_boxOk 8 ⟨1417, 1418, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_192 :
    ltS21_boxOk 8 ⟨1418, 1419, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_193 :
    ltS21_boxOk 8 ⟨1419, 1420, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_194 :
    ltS21_boxOk 8 ⟨1420, 1421, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_195 :
    ltS21_boxOk 8 ⟨1421, 1422, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_196 :
    ltS21_boxOk 8 ⟨1422, 1423, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_197 :
    ltS21_boxOk 8 ⟨1423, 1424, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_198 :
    ltS21_boxOk 8 ⟨1424, 1425, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_199 :
    ltS21_boxOk 8 ⟨1425, 1426, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_200 :
    ltS21_boxOk 8 ⟨1426, 1427, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_201 :
    ltS21_boxOk 8 ⟨1427, 1428, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_202 :
    ltS21_boxOk 8 ⟨1428, 1429, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_203 :
    ltS21_boxOk 8 ⟨1429, 1430, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_204 :
    ltS21_boxOk 8 ⟨1430, 1431, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_205 :
    ltS21_boxOk 8 ⟨1431, 1432, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_206 :
    ltS21_boxOk 8 ⟨1432, 1433, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_207 :
    ltS21_boxOk 8 ⟨1433, 1434, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_208 :
    ltS21_boxOk 8 ⟨717, 718, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_209 :
    ltS21_boxOk 8 ⟨718, 719, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_210 :
    ltS21_boxOk 8 ⟨719, 720, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_211 :
    ltS21_boxOk 8 ⟨720, 721, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_212 :
    ltS21_boxOk 8 ⟨721, 722, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_213 :
    ltS21_boxOk 8 ⟨722, 723, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_214 :
    ltS21_boxOk 8 ⟨723, 724, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_215 :
    ltS21_boxOk 8 ⟨724, 725, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_216 :
    ltS21_boxOk 8 ⟨725, 726, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_217 :
    ltS21_boxOk 8 ⟨726, 727, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_218 :
    ltS21_boxOk 8 ⟨727, 728, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_219 :
    ltS21_boxOk 8 ⟨728, 729, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_220 :
    ltS21_boxOk 8 ⟨729, 730, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_221 :
    ltS21_boxOk 8 ⟨730, 731, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_222 :
    ltS21_boxOk 8 ⟨731, 732, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_223 :
    ltS21_boxOk 8 ⟨732, 733, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_224 :
    ltS21_boxOk 8 ⟨733, 734, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_225 :
    ltS21_boxOk 8 ⟨734, 735, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_226 :
    ltS21_boxOk 8 ⟨735, 736, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_227 :
    ltS21_boxOk 8 ⟨736, 737, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_228 :
    ltS21_boxOk 8 ⟨737, 738, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_229 :
    ltS21_boxOk 8 ⟨738, 739, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_230 :
    ltS21_boxOk 8 ⟨739, 740, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_231 :
    ltS21_boxOk 8 ⟨740, 741, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_232 :
    ltS21_boxOk 8 ⟨741, 742, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_233 :
    ltS21_boxOk 8 ⟨742, 743, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_234 :
    ltS21_boxOk 8 ⟨743, 744, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_235 :
    ltS21_boxOk 8 ⟨744, 745, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_236 :
    ltS21_boxOk 8 ⟨745, 746, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_237 :
    ltS21_boxOk 8 ⟨746, 747, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_238 :
    ltS21_boxOk 8 ⟨747, 749, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_239 :
    ltS21_boxOk 8 ⟨749, 751, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_240 :
    ltS21_boxOk 8 ⟨751, 753, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_241 :
    ltS21_boxOk 8 ⟨753, 755, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_242 :
    ltS21_boxOk 8 ⟨755, 757, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_243 :
    ltS21_boxOk 8 ⟨757, 759, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_244 :
    ltS21_boxOk 8 ⟨759, 761, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_245 :
    ltS21_boxOk 8 ⟨761, 763, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_246 :
    ltS21_boxOk 8 ⟨763, 765, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_247 :
    ltS21_boxOk 8 ⟨765, 767, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_248 :
    ltS21_boxOk 8 ⟨767, 769, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_249 :
    ltS21_boxOk 8 ⟨769, 771, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_250 :
    ltS21_boxOk 8 ⟨771, 773, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_251 :
    ltS21_boxOk 8 ⟨773, 775, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_252 :
    ltS21_boxOk 8 ⟨775, 777, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_253 :
    ltS21_boxOk 8 ⟨777, 779, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_254 :
    ltS21_boxOk 8 ⟨779, 781, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_255 :
    ltS21_boxOk 8 ⟨781, 783, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_256 :
    ltS21_boxOk 8 ⟨783, 785, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_257 :
    ltS21_boxOk 8 ⟨785, 787, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_258 :
    ltS21_boxOk 8 ⟨787, 789, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_259 :
    ltS21_boxOk 8 ⟨789, 791, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_260 :
    ltS21_boxOk 8 ⟨791, 793, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_261 :
    ltS21_boxOk 8 ⟨793, 795, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_262 :
    ltS21_boxOk 8 ⟨795, 797, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_263 :
    ltS21_boxOk 8 ⟨797, 799, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_264 :
    ltS21_boxOk 8 ⟨799, 801, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_265 :
    ltS21_boxOk 8 ⟨801, 803, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_266 :
    ltS21_boxOk 8 ⟨803, 805, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_267 :
    ltS21_boxOk 8 ⟨805, 807, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_268 :
    ltS21_boxOk 8 ⟨807, 809, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_269 :
    ltS21_boxOk 8 ⟨809, 811, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_270 :
    ltS21_boxOk 8 ⟨811, 813, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_271 :
    ltS21_boxOk 8 ⟨813, 817, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_272 :
    ltS21_boxOk 8 ⟨817, 821, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_273 :
    ltS21_boxOk 8 ⟨821, 825, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_274 :
    ltS21_boxOk 8 ⟨825, 829, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_275 :
    ltS21_boxOk 8 ⟨829, 833, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_276 :
    ltS21_boxOk 8 ⟨833, 837, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_277 :
    ltS21_boxOk 8 ⟨837, 841, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_278 :
    ltS21_boxOk 8 ⟨841, 845, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_279 :
    ltS21_boxOk 8 ⟨845, 849, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_280 :
    ltS21_boxOk 8 ⟨849, 853, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_281 :
    ltS21_boxOk 8 ⟨853, 857, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_282 :
    ltS21_boxOk 8 ⟨857, 861, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_283 :
    ltS21_boxOk 8 ⟨861, 865, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_284 :
    ltS21_boxOk 8 ⟨865, 869, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_285 :
    ltS21_boxOk 8 ⟨869, 873, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_286 :
    ltS21_boxOk 8 ⟨873, 877, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_287 :
    ltS21_boxOk 8 ⟨877, 881, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_288 :
    ltS21_boxOk 8 ⟨881, 885, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_289 :
    ltS21_boxOk 8 ⟨885, 889, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_290 :
    ltS21_boxOk 8 ⟨889, 893, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_291 :
    ltS21_boxOk 8 ⟨893, 897, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_292 :
    ltS21_boxOk 8 ⟨897, 901, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_293 :
    ltS21_boxOk 8 ⟨901, 905, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_294 :
    ltS21_boxOk 8 ⟨905, 909, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_295 :
    ltS21_boxOk 8 ⟨909, 913, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_296 :
    ltS21_boxOk 8 ⟨913, 917, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_297 :
    ltS21_boxOk 8 ⟨917, 921, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_298 :
    ltS21_boxOk 8 ⟨921, 925, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_299 :
    ltS21_boxOk 8 ⟨925, 929, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_300 :
    ltS21_boxOk 8 ⟨929, 933, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_301 :
    ltS21_boxOk 8 ⟨933, 937, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_302 :
    ltS21_boxOk 8 ⟨937, 941, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_303 :
    ltS21_boxOk 8 ⟨941, 945, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_304 :
    ltS21_boxOk 8 ⟨945, 953, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_305 :
    ltS21_boxOk 8 ⟨953, 961, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_306 :
    ltS21_boxOk 8 ⟨961, 969, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_307 :
    ltS21_boxOk 8 ⟨969, 977, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_308 :
    ltS21_boxOk 8 ⟨977, 985, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_309 :
    ltS21_boxOk 8 ⟨985, 993, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_310 :
    ltS21_boxOk 8 ⟨993, 1001, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_311 :
    ltS21_boxOk 8 ⟨1001, 1009, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_312 :
    ltS21_boxOk 8 ⟨1009, 1017, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_313 :
    ltS21_boxOk 8 ⟨1017, 1025, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_314 :
    ltS21_boxOk 8 ⟨1025, 1033, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_315 :
    ltS21_boxOk 8 ⟨1033, 1041, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_316 :
    ltS21_boxOk 8 ⟨1041, 1049, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_317 :
    ltS21_boxOk 8 ⟨1049, 1057, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_318 :
    ltS21_boxOk 8 ⟨1057, 1065, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_319 :
    ltS21_boxOk 8 ⟨1065, 1073, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_320 :
    ltS21_boxOk 8 ⟨1073, 1081, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_321 :
    ltS21_boxOk 8 ⟨1081, 1089, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_322 :
    ltS21_boxOk 8 ⟨1089, 1097, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_323 :
    ltS21_boxOk 8 ⟨1097, 1105, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_324 :
    ltS21_boxOk 8 ⟨1105, 1113, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_325 :
    ltS21_boxOk 8 ⟨1113, 1121, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_326 :
    ltS21_boxOk 8 ⟨1121, 1129, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_327 :
    ltS21_boxOk 8 ⟨1129, 1137, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_328 :
    ltS21_boxOk 8 ⟨1137, 1145, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_329 :
    ltS21_boxOk 8 ⟨1145, 1153, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_330 :
    ltS21_boxOk 8 ⟨1153, 1161, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_331 :
    ltS21_boxOk 8 ⟨1161, 1169, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_332 :
    ltS21_boxOk 8 ⟨1169, 1185, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_333 :
    ltS21_boxOk 8 ⟨1185, 1201, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_334 :
    ltS21_boxOk 8 ⟨1201, 1217, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_335 :
    ltS21_boxOk 8 ⟨1217, 1233, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_336 :
    ltS21_boxOk 8 ⟨1233, 1249, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_337 :
    ltS21_boxOk 8 ⟨1249, 1265, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_338 :
    ltS21_boxOk 8 ⟨1265, 1281, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_339 :
    ltS21_boxOk 8 ⟨1281, 1297, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_340 :
    ltS21_boxOk 8 ⟨1297, 1313, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_341 :
    ltS21_boxOk 8 ⟨1313, 1329, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_342 :
    ltS21_boxOk 8 ⟨1329, 1345, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_343 :
    ltS21_boxOk 8 ⟨1345, 1361, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_344 :
    ltS21_boxOk 8 ⟨1361, 1377, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_345 :
    ltS21_boxOk 8 ⟨1377, 1393, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_346 :
    ltS21_boxOk 8 ⟨1393, 1409, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_347 :
    ltS21_boxOk 8 ⟨1409, 1425, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_348 :
    ltS21_boxOk 8 ⟨1425, 1441, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_349 :
    ltS21_boxOk 8 ⟨1441, 1457, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_350 :
    ltS21_boxOk 8 ⟨1457, 1473, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_351 :
    ltS21_boxOk 8 ⟨1473, 1489, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_352 :
    ltS21_boxOk 8 ⟨1489, 1505, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_353 :
    ltS21_boxOk 8 ⟨1505, 1521, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_354 :
    ltS21_boxOk 8 ⟨1521, 1537, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_355 :
    ltS21_boxOk 8 ⟨1537, 1569, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_356 :
    ltS21_boxOk 8 ⟨1569, 1601, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_357 :
    ltS21_boxOk 8 ⟨1601, 1633, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_358 :
    ltS21_boxOk 8 ⟨1633, 1665, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_359 :
    ltS21_boxOk 8 ⟨1665, 1697, 64, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_360 :
    ltS21_boxOk 8 ⟨1697, 1729, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_361 :
    ltS21_boxOk 8 ⟨1729, 1761, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_362 :
    ltS21_boxOk 8 ⟨1761, 1793, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_363 :
    ltS21_boxOk 8 ⟨1793, 1825, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_364 :
    ltS21_boxOk 8 ⟨1825, 1857, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_365 :
    ltS21_boxOk 8 ⟨1857, 1889, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_366 :
    ltS21_boxOk 8 ⟨1889, 1921, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_367 :
    ltS21_boxOk 8 ⟨1921, 1953, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_368 :
    ltS21_boxOk 8 ⟨1953, 1985, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_369 :
    ltS21_boxOk 8 ⟨1985, 2017, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_370 :
    ltS21_boxOk 8 ⟨2017, 2049, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_371 :
    ltS21_boxOk 8 ⟨2049, 2081, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_372 :
    ltS21_boxOk 8 ⟨2081, 2113, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_373 :
    ltS21_boxOk 8 ⟨2113, 2145, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_374 :
    ltS21_boxOk 8 ⟨2145, 2177, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_375 :
    ltS21_boxOk 8 ⟨2177, 2209, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_376 :
    ltS21_boxOk 8 ⟨2209, 2273, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_377 :
    ltS21_boxOk 8 ⟨2273, 2337, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_378 :
    ltS21_boxOk 8 ⟨2337, 2401, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_379 :
    ltS21_boxOk 8 ⟨2401, 2465, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_380 :
    ltS21_boxOk 8 ⟨2465, 2529, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_381 :
    ltS21_boxOk 8 ⟨2529, 2593, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_382 :
    ltS21_boxOk 8 ⟨2593, 2657, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_383 :
    ltS21_boxOk 8 ⟨2657, 2721, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_384 :
    ltS21_boxOk 8 ⟨2721, 2785, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_385 :
    ltS21_boxOk 8 ⟨2785, 2849, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_386 :
    ltS21_boxOk 8 ⟨2849, 2913, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_387 :
    ltS21_boxOk 8 ⟨2913, 2977, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_388 :
    ltS21_boxOk 8 ⟨2977, 3041, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_389 :
    ltS21_boxOk 8 ⟨3041, 3105, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_390 :
    ltS21_boxOk 8 ⟨3105, 3169, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_391 :
    ltS21_boxOk 8 ⟨3169, 3233, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_392 :
    ltS21_boxOk 8 ⟨3233, 3297, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_393 :
    ltS21_boxOk 8 ⟨3297, 3361, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_394 :
    ltS21_boxOk 8 ⟨3361, 3425, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_395 :
    ltS21_boxOk 8 ⟨3425, 3489, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_396 :
    ltS21_boxOk 8 ⟨3489, 3553, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_397 :
    ltS21_boxOk 8 ⟨3553, 3681, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_398 :
    ltS21_boxOk 8 ⟨7362, 7521, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_399 :
    ltS21_boxOk 8 ⟨7521, 7680, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      8 60 1
      604 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      8 60 1
      9 1 (ltS21_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_59 <|
  hr
private theorem ltS21_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      8 60 1
      664 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      8 60 1
      604 64 (ltS21_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_119 <|
  hr
private theorem ltS21_sp8_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      8 60 1
      1406 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      8 60 1
      664 64 (ltS21_sp8_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_179 <|
  hr
private theorem ltS21_sp8_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      8 60 1
      751 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      8 60 1
      1406 128 (ltS21_sp8_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_239 <|
  hr
private theorem ltS21_sp8_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      8 60 1
      929 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      8 60 1
      751 64 (ltS21_sp8_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_299 <|
  hr
private theorem ltS21_sp8_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      8 60 1
      1697 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      8 60 1
      929 64 (ltS21_sp8_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_359 <|
  hr
private theorem ltS21_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      8 60 1
      1697 64 ltS21_sp8_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp8_399 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS21_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      8 60 1
      9 1 ltS21_sp8_boxes = true :=
  ltS21_sp8_ok_s0 <|
  ltS21_sp8_ok_s1 <|
  ltS21_sp8_ok_s2 <|
  ltS21_sp8_ok_s3 <|
  ltS21_sp8_ok_s4 <|
  ltS21_sp8_ok_s5 <|
  ltS21_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
