/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Even Chunk 3 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_ev6_0 :
    hr2l_00_evBoxOk 6 ⟨896, 897, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_1 :
    hr2l_00_evBoxOk 6 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_2 :
    hr2l_00_evBoxOk 6 ⟨449, 450, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_3 :
    hr2l_00_evBoxOk 6 ⟨450, 451, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_4 :
    hr2l_00_evBoxOk 6 ⟨451, 452, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_5 :
    hr2l_00_evBoxOk 6 ⟨226, 227, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_6 :
    hr2l_00_evBoxOk 6 ⟨227, 228, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_7 :
    hr2l_00_evBoxOk 6 ⟨228, 229, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_8 :
    hr2l_00_evBoxOk 6 ⟨229, 230, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_9 :
    hr2l_00_evBoxOk 6 ⟨230, 231, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_10 :
    hr2l_00_evBoxOk 6 ⟨231, 232, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_11 :
    hr2l_00_evBoxOk 6 ⟨232, 233, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_12 :
    hr2l_00_evBoxOk 6 ⟨233, 234, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_13 :
    hr2l_00_evBoxOk 6 ⟨234, 235, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_14 :
    hr2l_00_evBoxOk 6 ⟨235, 236, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_15 :
    hr2l_00_evBoxOk 6 ⟨236, 237, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_16 :
    hr2l_00_evBoxOk 6 ⟨237, 238, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_17 :
    hr2l_00_evBoxOk 6 ⟨238, 239, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_18 :
    hr2l_00_evBoxOk 6 ⟨239, 240, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_19 :
    hr2l_00_evBoxOk 6 ⟨240, 241, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_20 :
    hr2l_00_evBoxOk 6 ⟨241, 242, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_21 :
    hr2l_00_evBoxOk 6 ⟨242, 243, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_22 :
    hr2l_00_evBoxOk 6 ⟨243, 244, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_23 :
    hr2l_00_evBoxOk 6 ⟨244, 245, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_24 :
    hr2l_00_evBoxOk 6 ⟨245, 246, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_25 :
    hr2l_00_evBoxOk 6 ⟨246, 247, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_26 :
    hr2l_00_evBoxOk 6 ⟨247, 248, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_27 :
    hr2l_00_evBoxOk 6 ⟨248, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_28 :
    hr2l_00_evBoxOk 6 ⟨249, 250, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_29 :
    hr2l_00_evBoxOk 6 ⟨250, 251, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_30 :
    hr2l_00_evBoxOk 6 ⟨251, 252, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_31 :
    hr2l_00_evBoxOk 6 ⟨252, 253, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_32 :
    hr2l_00_evBoxOk 6 ⟨253, 254, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_33 :
    hr2l_00_evBoxOk 6 ⟨254, 255, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_34 :
    hr2l_00_evBoxOk 6 ⟨255, 256, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_35 :
    hr2l_00_evBoxOk 6 ⟨256, 257, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_36 :
    hr2l_00_evBoxOk 6 ⟨257, 258, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_37 :
    hr2l_00_evBoxOk 6 ⟨258, 259, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_38 :
    hr2l_00_evBoxOk 6 ⟨259, 260, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_39 :
    hr2l_00_evBoxOk 6 ⟨260, 261, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_40 :
    hr2l_00_evBoxOk 6 ⟨261, 262, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_41 :
    hr2l_00_evBoxOk 6 ⟨262, 263, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_42 :
    hr2l_00_evBoxOk 6 ⟨263, 265, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_43 :
    hr2l_00_evBoxOk 6 ⟨265, 267, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_44 :
    hr2l_00_evBoxOk 6 ⟨267, 269, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_45 :
    hr2l_00_evBoxOk 6 ⟨269, 271, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_46 :
    hr2l_00_evBoxOk 6 ⟨271, 273, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_47 :
    hr2l_00_evBoxOk 6 ⟨273, 275, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_48 :
    hr2l_00_evBoxOk 6 ⟨275, 277, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_49 :
    hr2l_00_evBoxOk 6 ⟨277, 278, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_50 :
    hr2l_00_evBoxOk 6 ⟨278, 279, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_51 :
    hr2l_00_evBoxOk 6 ⟨279, 280, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_52 :
    hr2l_00_evBoxOk 6 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_53 :
    hr2l_00_evBoxOk 6 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_54 :
    hr2l_00_evBoxOk 6 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_55 :
    hr2l_00_evBoxOk 6 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_56 :
    hr2l_00_evBoxOk 6 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_57 :
    hr2l_00_evBoxOk 6 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_58 :
    hr2l_00_evBoxOk 6 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_59 :
    hr2l_00_evBoxOk 6 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_60 :
    hr2l_00_evBoxOk 6 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_61 :
    hr2l_00_evBoxOk 6 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_62 :
    hr2l_00_evBoxOk 6 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_63 :
    hr2l_00_evBoxOk 6 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_64 :
    hr2l_00_evBoxOk 6 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_65 :
    hr2l_00_evBoxOk 6 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_66 :
    hr2l_00_evBoxOk 6 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_67 :
    hr2l_00_evBoxOk 6 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_68 :
    hr2l_00_evBoxOk 6 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_69 :
    hr2l_00_evBoxOk 6 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_70 :
    hr2l_00_evBoxOk 6 ⟨298, 299, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_71 :
    hr2l_00_evBoxOk 6 ⟨299, 300, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_72 :
    hr2l_00_evBoxOk 6 ⟨300, 301, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_73 :
    hr2l_00_evBoxOk 6 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_74 :
    hr2l_00_evBoxOk 6 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_75 :
    hr2l_00_evBoxOk 6 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_76 :
    hr2l_00_evBoxOk 6 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_77 :
    hr2l_00_evBoxOk 6 ⟨606, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_78 :
    hr2l_00_evBoxOk 6 ⟨607, 608, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_79 :
    hr2l_00_evBoxOk 6 ⟨608, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_80 :
    hr2l_00_evBoxOk 6 ⟨609, 610, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_81 :
    hr2l_00_evBoxOk 6 ⟨610, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_82 :
    hr2l_00_evBoxOk 6 ⟨611, 612, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_83 :
    hr2l_00_evBoxOk 6 ⟨612, 613, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_84 :
    hr2l_00_evBoxOk 6 ⟨613, 614, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_85 :
    hr2l_00_evBoxOk 6 ⟨614, 615, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_86 :
    hr2l_00_evBoxOk 6 ⟨615, 616, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_87 :
    hr2l_00_evBoxOk 6 ⟨616, 617, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_88 :
    hr2l_00_evBoxOk 6 ⟨617, 618, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_89 :
    hr2l_00_evBoxOk 6 ⟨618, 619, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_90 :
    hr2l_00_evBoxOk 6 ⟨619, 620, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_91 :
    hr2l_00_evBoxOk 6 ⟨620, 621, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_92 :
    hr2l_00_evBoxOk 6 ⟨621, 622, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_93 :
    hr2l_00_evBoxOk 6 ⟨622, 623, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_94 :
    hr2l_00_evBoxOk 6 ⟨623, 624, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_95 :
    hr2l_00_evBoxOk 6 ⟨624, 625, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_96 :
    hr2l_00_evBoxOk 6 ⟨625, 626, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_97 :
    hr2l_00_evBoxOk 6 ⟨626, 627, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_98 :
    hr2l_00_evBoxOk 6 ⟨627, 628, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_99 :
    hr2l_00_evBoxOk 6 ⟨628, 629, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_100 :
    hr2l_00_evBoxOk 6 ⟨629, 630, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_101 :
    hr2l_00_evBoxOk 6 ⟨630, 631, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_102 :
    hr2l_00_evBoxOk 6 ⟨631, 632, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_103 :
    hr2l_00_evBoxOk 6 ⟨632, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_104 :
    hr2l_00_evBoxOk 6 ⟨633, 634, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_105 :
    hr2l_00_evBoxOk 6 ⟨634, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_106 :
    hr2l_00_evBoxOk 6 ⟨635, 636, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_107 :
    hr2l_00_evBoxOk 6 ⟨636, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_108 :
    hr2l_00_evBoxOk 6 ⟨637, 638, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_109 :
    hr2l_00_evBoxOk 6 ⟨638, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_110 :
    hr2l_00_evBoxOk 6 ⟨639, 640, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_111 :
    hr2l_00_evBoxOk 6 ⟨640, 641, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_112 :
    hr2l_00_evBoxOk 6 ⟨641, 642, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_113 :
    hr2l_00_evBoxOk 6 ⟨642, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_114 :
    hr2l_00_evBoxOk 6 ⟨643, 645, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_115 :
    hr2l_00_evBoxOk 6 ⟨645, 647, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_116 :
    hr2l_00_evBoxOk 6 ⟨647, 649, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_117 :
    hr2l_00_evBoxOk 6 ⟨649, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_118 :
    hr2l_00_evBoxOk 6 ⟨651, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_119 :
    hr2l_00_evBoxOk 6 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_120 :
    hr2l_00_evBoxOk 6 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_121 :
    hr2l_00_evBoxOk 6 ⟨657, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_122 :
    hr2l_00_evBoxOk 6 ⟨659, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_123 :
    hr2l_00_evBoxOk 6 ⟨661, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_124 :
    hr2l_00_evBoxOk 6 ⟨663, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_125 :
    hr2l_00_evBoxOk 6 ⟨665, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_126 :
    hr2l_00_evBoxOk 6 ⟨667, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_127 :
    hr2l_00_evBoxOk 6 ⟨669, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_128 :
    hr2l_00_evBoxOk 6 ⟨671, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_129 :
    hr2l_00_evBoxOk 6 ⟨673, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_130 :
    hr2l_00_evBoxOk 6 ⟨675, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_131 :
    hr2l_00_evBoxOk 6 ⟨677, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_132 :
    hr2l_00_evBoxOk 6 ⟨679, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_133 :
    hr2l_00_evBoxOk 6 ⟨681, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_134 :
    hr2l_00_evBoxOk 6 ⟨683, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_135 :
    hr2l_00_evBoxOk 6 ⟨685, 687, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_136 :
    hr2l_00_evBoxOk 6 ⟨687, 689, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_137 :
    hr2l_00_evBoxOk 6 ⟨689, 691, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_138 :
    hr2l_00_evBoxOk 6 ⟨691, 693, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_139 :
    hr2l_00_evBoxOk 6 ⟨693, 697, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_140 :
    hr2l_00_evBoxOk 6 ⟨697, 701, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_141 :
    hr2l_00_evBoxOk 6 ⟨701, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_142 :
    hr2l_00_evBoxOk 6 ⟨705, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_143 :
    hr2l_00_evBoxOk 6 ⟨709, 713, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_144 :
    hr2l_00_evBoxOk 6 ⟨713, 717, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_145 :
    hr2l_00_evBoxOk 6 ⟨717, 721, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_146 :
    hr2l_00_evBoxOk 6 ⟨721, 725, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_147 :
    hr2l_00_evBoxOk 6 ⟨725, 729, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_148 :
    hr2l_00_evBoxOk 6 ⟨729, 733, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_149 :
    hr2l_00_evBoxOk 6 ⟨733, 737, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_150 :
    hr2l_00_evBoxOk 6 ⟨737, 741, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_151 :
    hr2l_00_evBoxOk 6 ⟨741, 745, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_152 :
    hr2l_00_evBoxOk 6 ⟨745, 749, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_153 :
    hr2l_00_evBoxOk 6 ⟨749, 753, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_154 :
    hr2l_00_evBoxOk 6 ⟨753, 757, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_155 :
    hr2l_00_evBoxOk 6 ⟨757, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_156 :
    hr2l_00_evBoxOk 6 ⟨761, 765, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_157 :
    hr2l_00_evBoxOk 6 ⟨765, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_158 :
    hr2l_00_evBoxOk 6 ⟨769, 773, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_159 :
    hr2l_00_evBoxOk 6 ⟨773, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_160 :
    hr2l_00_evBoxOk 6 ⟨777, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_161 :
    hr2l_00_evBoxOk 6 ⟨781, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_162 :
    hr2l_00_evBoxOk 6 ⟨785, 789, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_163 :
    hr2l_00_evBoxOk 6 ⟨789, 793, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_164 :
    hr2l_00_evBoxOk 6 ⟨793, 797, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_165 :
    hr2l_00_evBoxOk 6 ⟨797, 801, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_166 :
    hr2l_00_evBoxOk 6 ⟨801, 805, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_167 :
    hr2l_00_evBoxOk 6 ⟨805, 809, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_168 :
    hr2l_00_evBoxOk 6 ⟨809, 813, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_169 :
    hr2l_00_evBoxOk 6 ⟨813, 821, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_170 :
    hr2l_00_evBoxOk 6 ⟨821, 829, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_171 :
    hr2l_00_evBoxOk 6 ⟨829, 837, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_172 :
    hr2l_00_evBoxOk 6 ⟨837, 845, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_173 :
    hr2l_00_evBoxOk 6 ⟨845, 853, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_174 :
    hr2l_00_evBoxOk 6 ⟨853, 861, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_175 :
    hr2l_00_evBoxOk 6 ⟨861, 869, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_176 :
    hr2l_00_evBoxOk 6 ⟨869, 877, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_177 :
    hr2l_00_evBoxOk 6 ⟨877, 885, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_178 :
    hr2l_00_evBoxOk 6 ⟨885, 893, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_179 :
    hr2l_00_evBoxOk 6 ⟨893, 901, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_180 :
    hr2l_00_evBoxOk 6 ⟨901, 909, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_181 :
    hr2l_00_evBoxOk 6 ⟨909, 917, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_182 :
    hr2l_00_evBoxOk 6 ⟨917, 925, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_183 :
    hr2l_00_evBoxOk 6 ⟨925, 933, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_184 :
    hr2l_00_evBoxOk 6 ⟨933, 941, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_185 :
    hr2l_00_evBoxOk 6 ⟨941, 949, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_186 :
    hr2l_00_evBoxOk 6 ⟨949, 957, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_187 :
    hr2l_00_evBoxOk 6 ⟨957, 965, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_188 :
    hr2l_00_evBoxOk 6 ⟨965, 973, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_189 :
    hr2l_00_evBoxOk 6 ⟨973, 989, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_190 :
    hr2l_00_evBoxOk 6 ⟨989, 1005, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_191 :
    hr2l_00_evBoxOk 6 ⟨1005, 1021, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_192 :
    hr2l_00_evBoxOk 6 ⟨1021, 1037, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_193 :
    hr2l_00_evBoxOk 6 ⟨1037, 1053, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_194 :
    hr2l_00_evBoxOk 6 ⟨1053, 1069, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_195 :
    hr2l_00_evBoxOk 6 ⟨1069, 1085, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_196 :
    hr2l_00_evBoxOk 6 ⟨1085, 1101, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_197 :
    hr2l_00_evBoxOk 6 ⟨1101, 1117, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_198 :
    hr2l_00_evBoxOk 6 ⟨1117, 1133, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_199 :
    hr2l_00_evBoxOk 6 ⟨1133, 1149, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_200 :
    hr2l_00_evBoxOk 6 ⟨1149, 1165, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_201 :
    hr2l_00_evBoxOk 6 ⟨1165, 1181, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_202 :
    hr2l_00_evBoxOk 6 ⟨1181, 1197, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_203 :
    hr2l_00_evBoxOk 6 ⟨1197, 1213, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_204 :
    hr2l_00_evBoxOk 6 ⟨1213, 1229, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_205 :
    hr2l_00_evBoxOk 6 ⟨1229, 1261, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_206 :
    hr2l_00_evBoxOk 6 ⟨1261, 1293, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_207 :
    hr2l_00_evBoxOk 6 ⟨1293, 1325, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_208 :
    hr2l_00_evBoxOk 6 ⟨1325, 1357, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_209 :
    hr2l_00_evBoxOk 6 ⟨1357, 1389, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_210 :
    hr2l_00_evBoxOk 6 ⟨1389, 1421, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_211 :
    hr2l_00_evBoxOk 6 ⟨1421, 1453, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_212 :
    hr2l_00_evBoxOk 6 ⟨1453, 1485, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_213 :
    hr2l_00_evBoxOk 6 ⟨1485, 1517, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_214 :
    hr2l_00_evBoxOk 6 ⟨1517, 1549, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_215 :
    hr2l_00_evBoxOk 6 ⟨1549, 1581, 64, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_216 :
    hr2l_00_evBoxOk 6 ⟨1581, 1613, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_217 :
    hr2l_00_evBoxOk 6 ⟨1613, 1645, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_218 :
    hr2l_00_evBoxOk 6 ⟨1645, 1677, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_219 :
    hr2l_00_evBoxOk 6 ⟨1677, 1709, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_220 :
    hr2l_00_evBoxOk 6 ⟨1709, 1741, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_221 :
    hr2l_00_evBoxOk 6 ⟨1741, 1805, 64, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_222 :
    hr2l_00_evBoxOk 6 ⟨1805, 1869, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_223 :
    hr2l_00_evBoxOk 6 ⟨1869, 1933, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_224 :
    hr2l_00_evBoxOk 6 ⟨1933, 1997, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_225 :
    hr2l_00_evBoxOk 6 ⟨1997, 2061, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_226 :
    hr2l_00_evBoxOk 6 ⟨2061, 2125, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_227 :
    hr2l_00_evBoxOk 6 ⟨2125, 2189, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_228 :
    hr2l_00_evBoxOk 6 ⟨2189, 2253, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_229 :
    hr2l_00_evBoxOk 6 ⟨2253, 2317, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_230 :
    hr2l_00_evBoxOk 6 ⟨2317, 2381, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_231 :
    hr2l_00_evBoxOk 6 ⟨2381, 2445, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_232 :
    hr2l_00_evBoxOk 6 ⟨2445, 2509, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_233 :
    hr2l_00_evBoxOk 6 ⟨2509, 2573, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_234 :
    hr2l_00_evBoxOk 6 ⟨2573, 2637, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_235 :
    hr2l_00_evBoxOk 6 ⟨2637, 2701, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_236 :
    hr2l_00_evBoxOk 6 ⟨2701, 2765, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_237 :
    hr2l_00_evBoxOk 6 ⟨2765, 2829, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_238 :
    hr2l_00_evBoxOk 6 ⟨2829, 2957, 64, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_239 :
    hr2l_00_evBoxOk 6 ⟨2957, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      6 48 1
      288 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      6 48 1
      7 1 (hr2l_00_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_59 <|
  hr
private theorem hr2l_00_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      6 48 1
      655 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      6 48 1
      288 32 (hr2l_00_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_119 <|
  hr
private theorem hr2l_00_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      6 48 1
      901 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      6 48 1
      655 64 (hr2l_00_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_179 <|
  hr
private theorem hr2l_00_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      6 48 1
      901 64 hr2l_00_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev6_239 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem hr2l_00_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      6 48 1
      7 1 hr2l_00_ev6_boxes = true :=
  hr2l_00_ev6_ok_s0 <|
  hr2l_00_ev6_ok_s1 <|
  hr2l_00_ev6_ok_s2 <|
  hr2l_00_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
