/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB406baCore

/-!
# Mixed Even Chunk 3 for `[0.517,0.5177]x[1.3525,1.355]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b4_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_06ba_ev6_0 :
    b4_06ba_evBoxOk 6 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_1 :
    b4_06ba_evBoxOk 6 ⟨449, 450, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_2 :
    b4_06ba_evBoxOk 6 ⟨450, 451, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_3 :
    b4_06ba_evBoxOk 6 ⟨451, 452, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_4 :
    b4_06ba_evBoxOk 6 ⟨452, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_5 :
    b4_06ba_evBoxOk 6 ⟨453, 454, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_6 :
    b4_06ba_evBoxOk 6 ⟨227, 228, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_7 :
    b4_06ba_evBoxOk 6 ⟨228, 229, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_8 :
    b4_06ba_evBoxOk 6 ⟨229, 230, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_9 :
    b4_06ba_evBoxOk 6 ⟨230, 231, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_10 :
    b4_06ba_evBoxOk 6 ⟨231, 232, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_11 :
    b4_06ba_evBoxOk 6 ⟨232, 233, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_12 :
    b4_06ba_evBoxOk 6 ⟨233, 234, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_13 :
    b4_06ba_evBoxOk 6 ⟨234, 235, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_14 :
    b4_06ba_evBoxOk 6 ⟨235, 236, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_15 :
    b4_06ba_evBoxOk 6 ⟨236, 237, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_16 :
    b4_06ba_evBoxOk 6 ⟨237, 238, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_17 :
    b4_06ba_evBoxOk 6 ⟨238, 239, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_18 :
    b4_06ba_evBoxOk 6 ⟨239, 240, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_19 :
    b4_06ba_evBoxOk 6 ⟨240, 241, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_20 :
    b4_06ba_evBoxOk 6 ⟨241, 242, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_21 :
    b4_06ba_evBoxOk 6 ⟨242, 243, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_22 :
    b4_06ba_evBoxOk 6 ⟨243, 245, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_23 :
    b4_06ba_evBoxOk 6 ⟨245, 247, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_24 :
    b4_06ba_evBoxOk 6 ⟨247, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_25 :
    b4_06ba_evBoxOk 6 ⟨249, 251, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_26 :
    b4_06ba_evBoxOk 6 ⟨251, 253, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_27 :
    b4_06ba_evBoxOk 6 ⟨253, 255, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_28 :
    b4_06ba_evBoxOk 6 ⟨255, 257, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_29 :
    b4_06ba_evBoxOk 6 ⟨257, 259, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_30 :
    b4_06ba_evBoxOk 6 ⟨259, 261, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_31 :
    b4_06ba_evBoxOk 6 ⟨261, 263, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_32 :
    b4_06ba_evBoxOk 6 ⟨263, 265, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_33 :
    b4_06ba_evBoxOk 6 ⟨265, 267, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_34 :
    b4_06ba_evBoxOk 6 ⟨267, 269, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_35 :
    b4_06ba_evBoxOk 6 ⟨269, 271, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_36 :
    b4_06ba_evBoxOk 6 ⟨271, 273, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_37 :
    b4_06ba_evBoxOk 6 ⟨273, 275, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_38 :
    b4_06ba_evBoxOk 6 ⟨275, 277, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_39 :
    b4_06ba_evBoxOk 6 ⟨277, 279, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_40 :
    b4_06ba_evBoxOk 6 ⟨279, 280, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_41 :
    b4_06ba_evBoxOk 6 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_42 :
    b4_06ba_evBoxOk 6 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_43 :
    b4_06ba_evBoxOk 6 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_44 :
    b4_06ba_evBoxOk 6 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_45 :
    b4_06ba_evBoxOk 6 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_46 :
    b4_06ba_evBoxOk 6 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_47 :
    b4_06ba_evBoxOk 6 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_48 :
    b4_06ba_evBoxOk 6 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_49 :
    b4_06ba_evBoxOk 6 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_50 :
    b4_06ba_evBoxOk 6 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_51 :
    b4_06ba_evBoxOk 6 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_52 :
    b4_06ba_evBoxOk 6 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_53 :
    b4_06ba_evBoxOk 6 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_54 :
    b4_06ba_evBoxOk 6 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_55 :
    b4_06ba_evBoxOk 6 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_56 :
    b4_06ba_evBoxOk 6 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_57 :
    b4_06ba_evBoxOk 6 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_58 :
    b4_06ba_evBoxOk 6 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_59 :
    b4_06ba_evBoxOk 6 ⟨298, 299, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_60 :
    b4_06ba_evBoxOk 6 ⟨299, 300, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_61 :
    b4_06ba_evBoxOk 6 ⟨300, 301, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_62 :
    b4_06ba_evBoxOk 6 ⟨301, 302, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_63 :
    b4_06ba_evBoxOk 6 ⟨302, 303, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_64 :
    b4_06ba_evBoxOk 6 ⟨303, 304, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_65 :
    b4_06ba_evBoxOk 6 ⟨304, 305, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_66 :
    b4_06ba_evBoxOk 6 ⟨610, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_67 :
    b4_06ba_evBoxOk 6 ⟨611, 612, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_68 :
    b4_06ba_evBoxOk 6 ⟨612, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_69 :
    b4_06ba_evBoxOk 6 ⟨613, 614, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_70 :
    b4_06ba_evBoxOk 6 ⟨614, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_71 :
    b4_06ba_evBoxOk 6 ⟨615, 616, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_72 :
    b4_06ba_evBoxOk 6 ⟨616, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_73 :
    b4_06ba_evBoxOk 6 ⟨617, 618, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_74 :
    b4_06ba_evBoxOk 6 ⟨618, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_75 :
    b4_06ba_evBoxOk 6 ⟨619, 620, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_76 :
    b4_06ba_evBoxOk 6 ⟨620, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_77 :
    b4_06ba_evBoxOk 6 ⟨621, 622, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_78 :
    b4_06ba_evBoxOk 6 ⟨622, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_79 :
    b4_06ba_evBoxOk 6 ⟨623, 624, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_80 :
    b4_06ba_evBoxOk 6 ⟨624, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_81 :
    b4_06ba_evBoxOk 6 ⟨625, 626, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_82 :
    b4_06ba_evBoxOk 6 ⟨626, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_83 :
    b4_06ba_evBoxOk 6 ⟨627, 628, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_84 :
    b4_06ba_evBoxOk 6 ⟨628, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_85 :
    b4_06ba_evBoxOk 6 ⟨629, 630, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_86 :
    b4_06ba_evBoxOk 6 ⟨630, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_87 :
    b4_06ba_evBoxOk 6 ⟨631, 632, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_88 :
    b4_06ba_evBoxOk 6 ⟨632, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_89 :
    b4_06ba_evBoxOk 6 ⟨633, 634, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_90 :
    b4_06ba_evBoxOk 6 ⟨634, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_91 :
    b4_06ba_evBoxOk 6 ⟨635, 637, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_92 :
    b4_06ba_evBoxOk 6 ⟨637, 639, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_93 :
    b4_06ba_evBoxOk 6 ⟨639, 641, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_94 :
    b4_06ba_evBoxOk 6 ⟨641, 643, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_95 :
    b4_06ba_evBoxOk 6 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_96 :
    b4_06ba_evBoxOk 6 ⟨645, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_97 :
    b4_06ba_evBoxOk 6 ⟨647, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_98 :
    b4_06ba_evBoxOk 6 ⟨649, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_99 :
    b4_06ba_evBoxOk 6 ⟨651, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_100 :
    b4_06ba_evBoxOk 6 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_101 :
    b4_06ba_evBoxOk 6 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_102 :
    b4_06ba_evBoxOk 6 ⟨657, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_103 :
    b4_06ba_evBoxOk 6 ⟨659, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_104 :
    b4_06ba_evBoxOk 6 ⟨661, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_105 :
    b4_06ba_evBoxOk 6 ⟨663, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_106 :
    b4_06ba_evBoxOk 6 ⟨665, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_107 :
    b4_06ba_evBoxOk 6 ⟨667, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_108 :
    b4_06ba_evBoxOk 6 ⟨669, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_109 :
    b4_06ba_evBoxOk 6 ⟨671, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_110 :
    b4_06ba_evBoxOk 6 ⟨673, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_111 :
    b4_06ba_evBoxOk 6 ⟨675, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_112 :
    b4_06ba_evBoxOk 6 ⟨677, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_113 :
    b4_06ba_evBoxOk 6 ⟨679, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_114 :
    b4_06ba_evBoxOk 6 ⟨681, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_115 :
    b4_06ba_evBoxOk 6 ⟨683, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_116 :
    b4_06ba_evBoxOk 6 ⟨685, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_117 :
    b4_06ba_evBoxOk 6 ⟨687, 689, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_118 :
    b4_06ba_evBoxOk 6 ⟨689, 691, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_119 :
    b4_06ba_evBoxOk 6 ⟨691, 693, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_120 :
    b4_06ba_evBoxOk 6 ⟨693, 695, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_121 :
    b4_06ba_evBoxOk 6 ⟨695, 697, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_122 :
    b4_06ba_evBoxOk 6 ⟨697, 701, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_123 :
    b4_06ba_evBoxOk 6 ⟨701, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_124 :
    b4_06ba_evBoxOk 6 ⟨705, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_125 :
    b4_06ba_evBoxOk 6 ⟨709, 713, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_126 :
    b4_06ba_evBoxOk 6 ⟨713, 717, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_127 :
    b4_06ba_evBoxOk 6 ⟨717, 721, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_128 :
    b4_06ba_evBoxOk 6 ⟨721, 725, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_129 :
    b4_06ba_evBoxOk 6 ⟨725, 729, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_130 :
    b4_06ba_evBoxOk 6 ⟨729, 733, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_131 :
    b4_06ba_evBoxOk 6 ⟨733, 737, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_132 :
    b4_06ba_evBoxOk 6 ⟨737, 741, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_133 :
    b4_06ba_evBoxOk 6 ⟨741, 745, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_134 :
    b4_06ba_evBoxOk 6 ⟨745, 749, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_135 :
    b4_06ba_evBoxOk 6 ⟨749, 753, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_136 :
    b4_06ba_evBoxOk 6 ⟨753, 757, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_137 :
    b4_06ba_evBoxOk 6 ⟨757, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_138 :
    b4_06ba_evBoxOk 6 ⟨761, 765, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_139 :
    b4_06ba_evBoxOk 6 ⟨765, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_140 :
    b4_06ba_evBoxOk 6 ⟨769, 773, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_141 :
    b4_06ba_evBoxOk 6 ⟨773, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_142 :
    b4_06ba_evBoxOk 6 ⟨777, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_143 :
    b4_06ba_evBoxOk 6 ⟨781, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_144 :
    b4_06ba_evBoxOk 6 ⟨785, 789, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_145 :
    b4_06ba_evBoxOk 6 ⟨789, 793, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_146 :
    b4_06ba_evBoxOk 6 ⟨793, 797, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_147 :
    b4_06ba_evBoxOk 6 ⟨797, 801, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_148 :
    b4_06ba_evBoxOk 6 ⟨801, 805, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_149 :
    b4_06ba_evBoxOk 6 ⟨805, 809, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_150 :
    b4_06ba_evBoxOk 6 ⟨809, 813, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_151 :
    b4_06ba_evBoxOk 6 ⟨813, 817, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_152 :
    b4_06ba_evBoxOk 6 ⟨817, 821, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_153 :
    b4_06ba_evBoxOk 6 ⟨821, 825, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_154 :
    b4_06ba_evBoxOk 6 ⟨825, 829, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_155 :
    b4_06ba_evBoxOk 6 ⟨829, 833, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_156 :
    b4_06ba_evBoxOk 6 ⟨833, 837, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_157 :
    b4_06ba_evBoxOk 6 ⟨837, 841, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_158 :
    b4_06ba_evBoxOk 6 ⟨841, 845, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_159 :
    b4_06ba_evBoxOk 6 ⟨845, 849, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_160 :
    b4_06ba_evBoxOk 6 ⟨849, 853, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_161 :
    b4_06ba_evBoxOk 6 ⟨853, 857, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_162 :
    b4_06ba_evBoxOk 6 ⟨857, 861, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_163 :
    b4_06ba_evBoxOk 6 ⟨861, 865, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_164 :
    b4_06ba_evBoxOk 6 ⟨865, 869, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_165 :
    b4_06ba_evBoxOk 6 ⟨869, 877, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_166 :
    b4_06ba_evBoxOk 6 ⟨877, 885, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_167 :
    b4_06ba_evBoxOk 6 ⟨885, 893, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_168 :
    b4_06ba_evBoxOk 6 ⟨893, 901, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_169 :
    b4_06ba_evBoxOk 6 ⟨901, 909, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_170 :
    b4_06ba_evBoxOk 6 ⟨909, 917, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_171 :
    b4_06ba_evBoxOk 6 ⟨917, 925, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_172 :
    b4_06ba_evBoxOk 6 ⟨925, 933, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_173 :
    b4_06ba_evBoxOk 6 ⟨933, 941, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_174 :
    b4_06ba_evBoxOk 6 ⟨941, 949, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_175 :
    b4_06ba_evBoxOk 6 ⟨949, 957, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_176 :
    b4_06ba_evBoxOk 6 ⟨957, 965, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_177 :
    b4_06ba_evBoxOk 6 ⟨965, 973, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_178 :
    b4_06ba_evBoxOk 6 ⟨973, 981, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_179 :
    b4_06ba_evBoxOk 6 ⟨981, 989, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_180 :
    b4_06ba_evBoxOk 6 ⟨989, 997, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_181 :
    b4_06ba_evBoxOk 6 ⟨997, 1005, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_182 :
    b4_06ba_evBoxOk 6 ⟨1005, 1013, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_183 :
    b4_06ba_evBoxOk 6 ⟨1013, 1021, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_184 :
    b4_06ba_evBoxOk 6 ⟨1021, 1029, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_185 :
    b4_06ba_evBoxOk 6 ⟨1029, 1037, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_186 :
    b4_06ba_evBoxOk 6 ⟨1037, 1045, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_187 :
    b4_06ba_evBoxOk 6 ⟨1045, 1053, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_188 :
    b4_06ba_evBoxOk 6 ⟨1053, 1069, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_189 :
    b4_06ba_evBoxOk 6 ⟨1069, 1085, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_190 :
    b4_06ba_evBoxOk 6 ⟨1085, 1101, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_191 :
    b4_06ba_evBoxOk 6 ⟨1101, 1117, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_192 :
    b4_06ba_evBoxOk 6 ⟨1117, 1133, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_193 :
    b4_06ba_evBoxOk 6 ⟨1133, 1149, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_194 :
    b4_06ba_evBoxOk 6 ⟨1149, 1165, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_195 :
    b4_06ba_evBoxOk 6 ⟨1165, 1181, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_196 :
    b4_06ba_evBoxOk 6 ⟨1181, 1197, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_197 :
    b4_06ba_evBoxOk 6 ⟨1197, 1213, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_198 :
    b4_06ba_evBoxOk 6 ⟨1213, 1229, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_199 :
    b4_06ba_evBoxOk 6 ⟨1229, 1245, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_200 :
    b4_06ba_evBoxOk 6 ⟨1245, 1261, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_201 :
    b4_06ba_evBoxOk 6 ⟨1261, 1277, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_202 :
    b4_06ba_evBoxOk 6 ⟨1277, 1293, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_203 :
    b4_06ba_evBoxOk 6 ⟨1293, 1309, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_204 :
    b4_06ba_evBoxOk 6 ⟨1309, 1325, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_205 :
    b4_06ba_evBoxOk 6 ⟨1325, 1341, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_206 :
    b4_06ba_evBoxOk 6 ⟨1341, 1357, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_207 :
    b4_06ba_evBoxOk 6 ⟨1357, 1373, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_208 :
    b4_06ba_evBoxOk 6 ⟨1373, 1405, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_209 :
    b4_06ba_evBoxOk 6 ⟨1405, 1437, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_210 :
    b4_06ba_evBoxOk 6 ⟨1437, 1469, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_211 :
    b4_06ba_evBoxOk 6 ⟨1469, 1501, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_212 :
    b4_06ba_evBoxOk 6 ⟨1501, 1533, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_213 :
    b4_06ba_evBoxOk 6 ⟨1533, 1565, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_214 :
    b4_06ba_evBoxOk 6 ⟨1565, 1597, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_215 :
    b4_06ba_evBoxOk 6 ⟨1597, 1629, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_216 :
    b4_06ba_evBoxOk 6 ⟨1629, 1661, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_217 :
    b4_06ba_evBoxOk 6 ⟨1661, 1693, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_218 :
    b4_06ba_evBoxOk 6 ⟨1693, 1725, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_219 :
    b4_06ba_evBoxOk 6 ⟨1725, 1757, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_220 :
    b4_06ba_evBoxOk 6 ⟨1757, 1789, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_221 :
    b4_06ba_evBoxOk 6 ⟨1789, 1821, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_222 :
    b4_06ba_evBoxOk 6 ⟨1821, 1853, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_223 :
    b4_06ba_evBoxOk 6 ⟨1853, 1885, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_224 :
    b4_06ba_evBoxOk 6 ⟨1885, 1917, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_225 :
    b4_06ba_evBoxOk 6 ⟨1917, 1949, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_226 :
    b4_06ba_evBoxOk 6 ⟨1949, 1981, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_227 :
    b4_06ba_evBoxOk 6 ⟨1981, 2013, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_228 :
    b4_06ba_evBoxOk 6 ⟨2013, 2077, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_229 :
    b4_06ba_evBoxOk 6 ⟨2077, 2141, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_230 :
    b4_06ba_evBoxOk 6 ⟨2141, 2205, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_231 :
    b4_06ba_evBoxOk 6 ⟨2205, 2269, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_232 :
    b4_06ba_evBoxOk 6 ⟨2269, 2333, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_233 :
    b4_06ba_evBoxOk 6 ⟨2333, 2397, 64, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_234 :
    b4_06ba_evBoxOk 6 ⟨2397, 2461, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_235 :
    b4_06ba_evBoxOk 6 ⟨2461, 2525, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_236 :
    b4_06ba_evBoxOk 6 ⟨2525, 2589, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_237 :
    b4_06ba_evBoxOk 6 ⟨2589, 2653, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_238 :
    b4_06ba_evBoxOk 6 ⟨2653, 2717, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_239 :
    b4_06ba_evBoxOk 6 ⟨2717, 2781, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_240 :
    b4_06ba_evBoxOk 6 ⟨2781, 2845, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_241 :
    b4_06ba_evBoxOk 6 ⟨2845, 2909, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_242 :
    b4_06ba_evBoxOk 6 ⟨2909, 2973, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_243 :
    b4_06ba_evBoxOk 6 ⟨2973, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      6 48 1
      299 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      6 48 1
      7 1 (b4_06ba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_59 <|
  hr
private theorem b4_06ba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      6 48 1
      693 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      6 48 1
      299 32 (b4_06ba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_119 <|
  hr
private theorem b4_06ba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      6 48 1
      989 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      6 48 1
      693 64 (b4_06ba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_179 <|
  hr
private theorem b4_06ba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      6 48 1
      2781 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      6 48 1
      989 64 (b4_06ba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_239 <|
  hr
private theorem b4_06ba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      6 48 1
      2781 64 b4_06ba_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev6_243 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b4_06ba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      6 48 1
      7 1 b4_06ba_ev6_boxes = true :=
  b4_06ba_ev6_ok_s0 <|
  b4_06ba_ev6_ok_s1 <|
  b4_06ba_ev6_ok_s2 <|
  b4_06ba_ev6_ok_s3 <|
  b4_06ba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
