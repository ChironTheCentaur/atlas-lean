/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo01aCore

/-!
# Mixed Even Chunk 3 for `[0.512,0.5135]x[1.33875,1.340625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m7bblo_01a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_01a_ev6_0 :
    m7bblo_01a_evBoxOk 6 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_1 :
    m7bblo_01a_evBoxOk 6 ⟨449, 450, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_2 :
    m7bblo_01a_evBoxOk 6 ⟨225, 226, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_3 :
    m7bblo_01a_evBoxOk 6 ⟨226, 227, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_4 :
    m7bblo_01a_evBoxOk 6 ⟨227, 228, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_5 :
    m7bblo_01a_evBoxOk 6 ⟨228, 229, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_6 :
    m7bblo_01a_evBoxOk 6 ⟨229, 230, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_7 :
    m7bblo_01a_evBoxOk 6 ⟨230, 231, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_8 :
    m7bblo_01a_evBoxOk 6 ⟨231, 232, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_9 :
    m7bblo_01a_evBoxOk 6 ⟨232, 233, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_10 :
    m7bblo_01a_evBoxOk 6 ⟨233, 235, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_11 :
    m7bblo_01a_evBoxOk 6 ⟨235, 237, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_12 :
    m7bblo_01a_evBoxOk 6 ⟨237, 239, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_13 :
    m7bblo_01a_evBoxOk 6 ⟨239, 241, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_14 :
    m7bblo_01a_evBoxOk 6 ⟨241, 243, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_15 :
    m7bblo_01a_evBoxOk 6 ⟨243, 245, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_16 :
    m7bblo_01a_evBoxOk 6 ⟨245, 247, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_17 :
    m7bblo_01a_evBoxOk 6 ⟨247, 249, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_18 :
    m7bblo_01a_evBoxOk 6 ⟨249, 251, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_19 :
    m7bblo_01a_evBoxOk 6 ⟨251, 253, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_20 :
    m7bblo_01a_evBoxOk 6 ⟨253, 255, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_21 :
    m7bblo_01a_evBoxOk 6 ⟨255, 257, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_22 :
    m7bblo_01a_evBoxOk 6 ⟨257, 259, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_23 :
    m7bblo_01a_evBoxOk 6 ⟨259, 261, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_24 :
    m7bblo_01a_evBoxOk 6 ⟨261, 263, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_25 :
    m7bblo_01a_evBoxOk 6 ⟨263, 265, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_26 :
    m7bblo_01a_evBoxOk 6 ⟨265, 267, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_27 :
    m7bblo_01a_evBoxOk 6 ⟨267, 269, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_28 :
    m7bblo_01a_evBoxOk 6 ⟨269, 271, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_29 :
    m7bblo_01a_evBoxOk 6 ⟨271, 273, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_30 :
    m7bblo_01a_evBoxOk 6 ⟨273, 275, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_31 :
    m7bblo_01a_evBoxOk 6 ⟨275, 277, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_32 :
    m7bblo_01a_evBoxOk 6 ⟨277, 279, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_33 :
    m7bblo_01a_evBoxOk 6 ⟨279, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_34 :
    m7bblo_01a_evBoxOk 6 ⟨281, 283, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_35 :
    m7bblo_01a_evBoxOk 6 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_36 :
    m7bblo_01a_evBoxOk 6 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_37 :
    m7bblo_01a_evBoxOk 6 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_38 :
    m7bblo_01a_evBoxOk 6 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_39 :
    m7bblo_01a_evBoxOk 6 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_40 :
    m7bblo_01a_evBoxOk 6 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_41 :
    m7bblo_01a_evBoxOk 6 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_42 :
    m7bblo_01a_evBoxOk 6 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_43 :
    m7bblo_01a_evBoxOk 6 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_44 :
    m7bblo_01a_evBoxOk 6 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_45 :
    m7bblo_01a_evBoxOk 6 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_46 :
    m7bblo_01a_evBoxOk 6 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_47 :
    m7bblo_01a_evBoxOk 6 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_48 :
    m7bblo_01a_evBoxOk 6 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_49 :
    m7bblo_01a_evBoxOk 6 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_50 :
    m7bblo_01a_evBoxOk 6 ⟨298, 299, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_51 :
    m7bblo_01a_evBoxOk 6 ⟨299, 300, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_52 :
    m7bblo_01a_evBoxOk 6 ⟨300, 301, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_53 :
    m7bblo_01a_evBoxOk 6 ⟨301, 302, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_54 :
    m7bblo_01a_evBoxOk 6 ⟨302, 303, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_55 :
    m7bblo_01a_evBoxOk 6 ⟨303, 304, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_56 :
    m7bblo_01a_evBoxOk 6 ⟨304, 305, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_57 :
    m7bblo_01a_evBoxOk 6 ⟨305, 306, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_58 :
    m7bblo_01a_evBoxOk 6 ⟨306, 307, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_59 :
    m7bblo_01a_evBoxOk 6 ⟨307, 308, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_60 :
    m7bblo_01a_evBoxOk 6 ⟨616, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_61 :
    m7bblo_01a_evBoxOk 6 ⟨617, 618, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_62 :
    m7bblo_01a_evBoxOk 6 ⟨618, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_63 :
    m7bblo_01a_evBoxOk 6 ⟨619, 620, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_64 :
    m7bblo_01a_evBoxOk 6 ⟨620, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_65 :
    m7bblo_01a_evBoxOk 6 ⟨621, 622, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_66 :
    m7bblo_01a_evBoxOk 6 ⟨622, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_67 :
    m7bblo_01a_evBoxOk 6 ⟨623, 624, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_68 :
    m7bblo_01a_evBoxOk 6 ⟨624, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_69 :
    m7bblo_01a_evBoxOk 6 ⟨625, 626, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_70 :
    m7bblo_01a_evBoxOk 6 ⟨626, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_71 :
    m7bblo_01a_evBoxOk 6 ⟨627, 628, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_72 :
    m7bblo_01a_evBoxOk 6 ⟨628, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_73 :
    m7bblo_01a_evBoxOk 6 ⟨629, 631, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_74 :
    m7bblo_01a_evBoxOk 6 ⟨631, 633, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_75 :
    m7bblo_01a_evBoxOk 6 ⟨633, 635, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_76 :
    m7bblo_01a_evBoxOk 6 ⟨635, 637, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_77 :
    m7bblo_01a_evBoxOk 6 ⟨637, 639, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_78 :
    m7bblo_01a_evBoxOk 6 ⟨639, 641, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_79 :
    m7bblo_01a_evBoxOk 6 ⟨641, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_80 :
    m7bblo_01a_evBoxOk 6 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_81 :
    m7bblo_01a_evBoxOk 6 ⟨645, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_82 :
    m7bblo_01a_evBoxOk 6 ⟨647, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_83 :
    m7bblo_01a_evBoxOk 6 ⟨649, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_84 :
    m7bblo_01a_evBoxOk 6 ⟨651, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_85 :
    m7bblo_01a_evBoxOk 6 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_86 :
    m7bblo_01a_evBoxOk 6 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_87 :
    m7bblo_01a_evBoxOk 6 ⟨657, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_88 :
    m7bblo_01a_evBoxOk 6 ⟨659, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_89 :
    m7bblo_01a_evBoxOk 6 ⟨661, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_90 :
    m7bblo_01a_evBoxOk 6 ⟨663, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_91 :
    m7bblo_01a_evBoxOk 6 ⟨665, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_92 :
    m7bblo_01a_evBoxOk 6 ⟨667, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_93 :
    m7bblo_01a_evBoxOk 6 ⟨669, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_94 :
    m7bblo_01a_evBoxOk 6 ⟨671, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_95 :
    m7bblo_01a_evBoxOk 6 ⟨673, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_96 :
    m7bblo_01a_evBoxOk 6 ⟨675, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_97 :
    m7bblo_01a_evBoxOk 6 ⟨677, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_98 :
    m7bblo_01a_evBoxOk 6 ⟨679, 681, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_99 :
    m7bblo_01a_evBoxOk 6 ⟨681, 683, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_100 :
    m7bblo_01a_evBoxOk 6 ⟨683, 687, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_101 :
    m7bblo_01a_evBoxOk 6 ⟨687, 691, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_102 :
    m7bblo_01a_evBoxOk 6 ⟨691, 695, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_103 :
    m7bblo_01a_evBoxOk 6 ⟨695, 699, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_104 :
    m7bblo_01a_evBoxOk 6 ⟨699, 703, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_105 :
    m7bblo_01a_evBoxOk 6 ⟨703, 707, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_106 :
    m7bblo_01a_evBoxOk 6 ⟨707, 711, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_107 :
    m7bblo_01a_evBoxOk 6 ⟨711, 715, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_108 :
    m7bblo_01a_evBoxOk 6 ⟨715, 719, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_109 :
    m7bblo_01a_evBoxOk 6 ⟨719, 723, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_110 :
    m7bblo_01a_evBoxOk 6 ⟨723, 727, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_111 :
    m7bblo_01a_evBoxOk 6 ⟨727, 731, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_112 :
    m7bblo_01a_evBoxOk 6 ⟨731, 735, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_113 :
    m7bblo_01a_evBoxOk 6 ⟨735, 739, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_114 :
    m7bblo_01a_evBoxOk 6 ⟨739, 743, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_115 :
    m7bblo_01a_evBoxOk 6 ⟨743, 747, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_116 :
    m7bblo_01a_evBoxOk 6 ⟨747, 751, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_117 :
    m7bblo_01a_evBoxOk 6 ⟨751, 755, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_118 :
    m7bblo_01a_evBoxOk 6 ⟨755, 759, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_119 :
    m7bblo_01a_evBoxOk 6 ⟨759, 763, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_120 :
    m7bblo_01a_evBoxOk 6 ⟨763, 767, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_121 :
    m7bblo_01a_evBoxOk 6 ⟨767, 771, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_122 :
    m7bblo_01a_evBoxOk 6 ⟨771, 775, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_123 :
    m7bblo_01a_evBoxOk 6 ⟨775, 779, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_124 :
    m7bblo_01a_evBoxOk 6 ⟨779, 783, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_125 :
    m7bblo_01a_evBoxOk 6 ⟨783, 787, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_126 :
    m7bblo_01a_evBoxOk 6 ⟨787, 791, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_127 :
    m7bblo_01a_evBoxOk 6 ⟨791, 795, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_128 :
    m7bblo_01a_evBoxOk 6 ⟨795, 799, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_129 :
    m7bblo_01a_evBoxOk 6 ⟨799, 803, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_130 :
    m7bblo_01a_evBoxOk 6 ⟨803, 811, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_131 :
    m7bblo_01a_evBoxOk 6 ⟨811, 819, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_132 :
    m7bblo_01a_evBoxOk 6 ⟨819, 827, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_133 :
    m7bblo_01a_evBoxOk 6 ⟨827, 835, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_134 :
    m7bblo_01a_evBoxOk 6 ⟨835, 843, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_135 :
    m7bblo_01a_evBoxOk 6 ⟨843, 851, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_136 :
    m7bblo_01a_evBoxOk 6 ⟨851, 859, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_137 :
    m7bblo_01a_evBoxOk 6 ⟨859, 867, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_138 :
    m7bblo_01a_evBoxOk 6 ⟨867, 875, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_139 :
    m7bblo_01a_evBoxOk 6 ⟨875, 883, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_140 :
    m7bblo_01a_evBoxOk 6 ⟨883, 891, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_141 :
    m7bblo_01a_evBoxOk 6 ⟨891, 899, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_142 :
    m7bblo_01a_evBoxOk 6 ⟨899, 907, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_143 :
    m7bblo_01a_evBoxOk 6 ⟨907, 915, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_144 :
    m7bblo_01a_evBoxOk 6 ⟨915, 923, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_145 :
    m7bblo_01a_evBoxOk 6 ⟨923, 931, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_146 :
    m7bblo_01a_evBoxOk 6 ⟨931, 939, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_147 :
    m7bblo_01a_evBoxOk 6 ⟨939, 947, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_148 :
    m7bblo_01a_evBoxOk 6 ⟨947, 955, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_149 :
    m7bblo_01a_evBoxOk 6 ⟨955, 963, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_150 :
    m7bblo_01a_evBoxOk 6 ⟨963, 971, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_151 :
    m7bblo_01a_evBoxOk 6 ⟨971, 979, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_152 :
    m7bblo_01a_evBoxOk 6 ⟨979, 987, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_153 :
    m7bblo_01a_evBoxOk 6 ⟨987, 1003, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_154 :
    m7bblo_01a_evBoxOk 6 ⟨1003, 1019, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_155 :
    m7bblo_01a_evBoxOk 6 ⟨1019, 1035, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_156 :
    m7bblo_01a_evBoxOk 6 ⟨1035, 1051, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_157 :
    m7bblo_01a_evBoxOk 6 ⟨1051, 1067, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_158 :
    m7bblo_01a_evBoxOk 6 ⟨1067, 1083, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_159 :
    m7bblo_01a_evBoxOk 6 ⟨1083, 1099, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_160 :
    m7bblo_01a_evBoxOk 6 ⟨1099, 1115, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_161 :
    m7bblo_01a_evBoxOk 6 ⟨1115, 1131, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_162 :
    m7bblo_01a_evBoxOk 6 ⟨1131, 1147, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_163 :
    m7bblo_01a_evBoxOk 6 ⟨1147, 1163, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_164 :
    m7bblo_01a_evBoxOk 6 ⟨1163, 1179, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_165 :
    m7bblo_01a_evBoxOk 6 ⟨1179, 1195, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_166 :
    m7bblo_01a_evBoxOk 6 ⟨1195, 1211, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_167 :
    m7bblo_01a_evBoxOk 6 ⟨1211, 1227, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_168 :
    m7bblo_01a_evBoxOk 6 ⟨1227, 1243, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_169 :
    m7bblo_01a_evBoxOk 6 ⟨1243, 1259, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_170 :
    m7bblo_01a_evBoxOk 6 ⟨1259, 1291, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_171 :
    m7bblo_01a_evBoxOk 6 ⟨1291, 1323, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_172 :
    m7bblo_01a_evBoxOk 6 ⟨1323, 1355, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_173 :
    m7bblo_01a_evBoxOk 6 ⟨1355, 1387, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_174 :
    m7bblo_01a_evBoxOk 6 ⟨1387, 1419, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_175 :
    m7bblo_01a_evBoxOk 6 ⟨1419, 1451, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_176 :
    m7bblo_01a_evBoxOk 6 ⟨1451, 1483, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_177 :
    m7bblo_01a_evBoxOk 6 ⟨1483, 1515, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_178 :
    m7bblo_01a_evBoxOk 6 ⟨1515, 1547, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_179 :
    m7bblo_01a_evBoxOk 6 ⟨1547, 1579, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_180 :
    m7bblo_01a_evBoxOk 6 ⟨1579, 1611, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_181 :
    m7bblo_01a_evBoxOk 6 ⟨1611, 1643, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_182 :
    m7bblo_01a_evBoxOk 6 ⟨1643, 1675, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_183 :
    m7bblo_01a_evBoxOk 6 ⟨1675, 1707, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_184 :
    m7bblo_01a_evBoxOk 6 ⟨1707, 1739, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_185 :
    m7bblo_01a_evBoxOk 6 ⟨1739, 1771, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_186 :
    m7bblo_01a_evBoxOk 6 ⟨1771, 1803, 64, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_187 :
    m7bblo_01a_evBoxOk 6 ⟨1803, 1867, 64, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_188 :
    m7bblo_01a_evBoxOk 6 ⟨1867, 1931, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_189 :
    m7bblo_01a_evBoxOk 6 ⟨1931, 1995, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_190 :
    m7bblo_01a_evBoxOk 6 ⟨1995, 2059, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_191 :
    m7bblo_01a_evBoxOk 6 ⟨2059, 2123, 64, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_192 :
    m7bblo_01a_evBoxOk 6 ⟨2123, 2187, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_193 :
    m7bblo_01a_evBoxOk 6 ⟨2187, 2251, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_194 :
    m7bblo_01a_evBoxOk 6 ⟨2251, 2315, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_195 :
    m7bblo_01a_evBoxOk 6 ⟨2315, 2379, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_196 :
    m7bblo_01a_evBoxOk 6 ⟨2379, 2443, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_197 :
    m7bblo_01a_evBoxOk 6 ⟨2443, 2507, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_198 :
    m7bblo_01a_evBoxOk 6 ⟨2507, 2571, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_199 :
    m7bblo_01a_evBoxOk 6 ⟨2571, 2635, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_200 :
    m7bblo_01a_evBoxOk 6 ⟨2635, 2699, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_201 :
    m7bblo_01a_evBoxOk 6 ⟨2699, 2763, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_202 :
    m7bblo_01a_evBoxOk 6 ⟨2763, 2827, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_203 :
    m7bblo_01a_evBoxOk 6 ⟨2827, 2891, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_204 :
    m7bblo_01a_evBoxOk 6 ⟨2891, 2955, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_205 :
    m7bblo_01a_evBoxOk 6 ⟨2955, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_01a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_01a_m11 m7bblo_01a_m12 m7bblo_01a_m22
      m7bblo_01a_m11Col m7bblo_01a_m12Col m7bblo_01a_m22Col
      m7bblo_01a_hsI m7bblo_01a_hσI m7bblo_01a_heI
      6 48 1
      308 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_01a_m11 m7bblo_01a_m12 m7bblo_01a_m22
      m7bblo_01a_m11Col m7bblo_01a_m12Col m7bblo_01a_m22Col
      m7bblo_01a_hsI m7bblo_01a_hσI m7bblo_01a_heI
      6 48 1
      7 1 (m7bblo_01a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_59 <|
  hr
private theorem m7bblo_01a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_01a_m11 m7bblo_01a_m12 m7bblo_01a_m22
      m7bblo_01a_m11Col m7bblo_01a_m12Col m7bblo_01a_m22Col
      m7bblo_01a_hsI m7bblo_01a_hσI m7bblo_01a_heI
      6 48 1
      763 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_01a_m11 m7bblo_01a_m12 m7bblo_01a_m22
      m7bblo_01a_m11Col m7bblo_01a_m12Col m7bblo_01a_m22Col
      m7bblo_01a_hsI m7bblo_01a_hσI m7bblo_01a_heI
      6 48 1
      308 32 (m7bblo_01a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_119 <|
  hr
private theorem m7bblo_01a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_01a_m11 m7bblo_01a_m12 m7bblo_01a_m22
      m7bblo_01a_m11Col m7bblo_01a_m12Col m7bblo_01a_m22Col
      m7bblo_01a_hsI m7bblo_01a_hσI m7bblo_01a_heI
      6 48 1
      1579 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_01a_m11 m7bblo_01a_m12 m7bblo_01a_m22
      m7bblo_01a_m11Col m7bblo_01a_m12Col m7bblo_01a_m22Col
      m7bblo_01a_hsI m7bblo_01a_hσI m7bblo_01a_heI
      6 48 1
      763 64 (m7bblo_01a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_179 <|
  hr
private theorem m7bblo_01a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_01a_m11 m7bblo_01a_m12 m7bblo_01a_m22
      m7bblo_01a_m11Col m7bblo_01a_m12Col m7bblo_01a_m22Col
      m7bblo_01a_hsI m7bblo_01a_hσI m7bblo_01a_heI
      6 48 1
      1579 64 m7bblo_01a_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_01a_ev6_205 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bblo_01a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_01a_m11 m7bblo_01a_m12 m7bblo_01a_m22
      m7bblo_01a_m11Col m7bblo_01a_m12Col m7bblo_01a_m22Col
      m7bblo_01a_hsI m7bblo_01a_hσI m7bblo_01a_heI
      6 48 1
      7 1 m7bblo_01a_ev6_boxes = true :=
  m7bblo_01a_ev6_ok_s0 <|
  m7bblo_01a_ev6_ok_s1 <|
  m7bblo_01a_ev6_ok_s2 <|
  m7bblo_01a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
