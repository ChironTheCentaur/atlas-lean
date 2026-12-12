/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B14aCore

/-!
# Mixed Even Chunk 3 for `[0.515,0.516]x[1.35,1.3525]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m8b_14a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_14a_ev6_0 :
    m8b_14a_evBoxOk 6 ⟨448, 449, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_1 :
    m8b_14a_evBoxOk 6 ⟨449, 450, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_2 :
    m8b_14a_evBoxOk 6 ⟨450, 451, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_3 :
    m8b_14a_evBoxOk 6 ⟨451, 452, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_4 :
    m8b_14a_evBoxOk 6 ⟨452, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_5 :
    m8b_14a_evBoxOk 6 ⟨453, 454, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_6 :
    m8b_14a_evBoxOk 6 ⟨454, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_7 :
    m8b_14a_evBoxOk 6 ⟨455, 456, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_8 :
    m8b_14a_evBoxOk 6 ⟨456, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_9 :
    m8b_14a_evBoxOk 6 ⟨457, 458, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_10 :
    m8b_14a_evBoxOk 6 ⟨229, 230, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_11 :
    m8b_14a_evBoxOk 6 ⟨230, 231, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_12 :
    m8b_14a_evBoxOk 6 ⟨231, 232, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_13 :
    m8b_14a_evBoxOk 6 ⟨232, 233, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_14 :
    m8b_14a_evBoxOk 6 ⟨233, 234, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_15 :
    m8b_14a_evBoxOk 6 ⟨234, 235, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_16 :
    m8b_14a_evBoxOk 6 ⟨235, 236, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_17 :
    m8b_14a_evBoxOk 6 ⟨236, 237, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_18 :
    m8b_14a_evBoxOk 6 ⟨237, 238, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_19 :
    m8b_14a_evBoxOk 6 ⟨238, 239, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_20 :
    m8b_14a_evBoxOk 6 ⟨239, 240, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_21 :
    m8b_14a_evBoxOk 6 ⟨240, 241, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_22 :
    m8b_14a_evBoxOk 6 ⟨241, 242, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_23 :
    m8b_14a_evBoxOk 6 ⟨242, 243, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_24 :
    m8b_14a_evBoxOk 6 ⟨243, 244, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_25 :
    m8b_14a_evBoxOk 6 ⟨244, 245, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_26 :
    m8b_14a_evBoxOk 6 ⟨245, 246, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_27 :
    m8b_14a_evBoxOk 6 ⟨123, 124, 16, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_28 :
    m8b_14a_evBoxOk 6 ⟨124, 125, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_29 :
    m8b_14a_evBoxOk 6 ⟨125, 126, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_30 :
    m8b_14a_evBoxOk 6 ⟨126, 127, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_31 :
    m8b_14a_evBoxOk 6 ⟨127, 128, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_32 :
    m8b_14a_evBoxOk 6 ⟨128, 129, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_33 :
    m8b_14a_evBoxOk 6 ⟨129, 130, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_34 :
    m8b_14a_evBoxOk 6 ⟨130, 131, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_35 :
    m8b_14a_evBoxOk 6 ⟨131, 132, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_36 :
    m8b_14a_evBoxOk 6 ⟨132, 133, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_37 :
    m8b_14a_evBoxOk 6 ⟨133, 134, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_38 :
    m8b_14a_evBoxOk 6 ⟨134, 135, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_39 :
    m8b_14a_evBoxOk 6 ⟨135, 136, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_40 :
    m8b_14a_evBoxOk 6 ⟨136, 137, 16, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_41 :
    m8b_14a_evBoxOk 6 ⟨274, 275, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_42 :
    m8b_14a_evBoxOk 6 ⟨275, 276, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_43 :
    m8b_14a_evBoxOk 6 ⟨276, 277, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_44 :
    m8b_14a_evBoxOk 6 ⟨277, 278, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_45 :
    m8b_14a_evBoxOk 6 ⟨278, 279, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_46 :
    m8b_14a_evBoxOk 6 ⟨279, 280, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_47 :
    m8b_14a_evBoxOk 6 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_48 :
    m8b_14a_evBoxOk 6 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_49 :
    m8b_14a_evBoxOk 6 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_50 :
    m8b_14a_evBoxOk 6 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_51 :
    m8b_14a_evBoxOk 6 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_52 :
    m8b_14a_evBoxOk 6 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_53 :
    m8b_14a_evBoxOk 6 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_54 :
    m8b_14a_evBoxOk 6 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_55 :
    m8b_14a_evBoxOk 6 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_56 :
    m8b_14a_evBoxOk 6 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_57 :
    m8b_14a_evBoxOk 6 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_58 :
    m8b_14a_evBoxOk 6 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_59 :
    m8b_14a_evBoxOk 6 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_60 :
    m8b_14a_evBoxOk 6 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_61 :
    m8b_14a_evBoxOk 6 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_62 :
    m8b_14a_evBoxOk 6 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_63 :
    m8b_14a_evBoxOk 6 ⟨296, 297, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_64 :
    m8b_14a_evBoxOk 6 ⟨297, 298, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_65 :
    m8b_14a_evBoxOk 6 ⟨298, 299, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_66 :
    m8b_14a_evBoxOk 6 ⟨299, 300, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_67 :
    m8b_14a_evBoxOk 6 ⟨600, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_68 :
    m8b_14a_evBoxOk 6 ⟨601, 602, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_69 :
    m8b_14a_evBoxOk 6 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_70 :
    m8b_14a_evBoxOk 6 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_71 :
    m8b_14a_evBoxOk 6 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_72 :
    m8b_14a_evBoxOk 6 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_73 :
    m8b_14a_evBoxOk 6 ⟨606, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_74 :
    m8b_14a_evBoxOk 6 ⟨607, 608, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_75 :
    m8b_14a_evBoxOk 6 ⟨608, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_76 :
    m8b_14a_evBoxOk 6 ⟨609, 610, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_77 :
    m8b_14a_evBoxOk 6 ⟨610, 611, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_78 :
    m8b_14a_evBoxOk 6 ⟨611, 612, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_79 :
    m8b_14a_evBoxOk 6 ⟨612, 613, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_80 :
    m8b_14a_evBoxOk 6 ⟨613, 614, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_81 :
    m8b_14a_evBoxOk 6 ⟨614, 615, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_82 :
    m8b_14a_evBoxOk 6 ⟨615, 616, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_83 :
    m8b_14a_evBoxOk 6 ⟨616, 617, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_84 :
    m8b_14a_evBoxOk 6 ⟨617, 618, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_85 :
    m8b_14a_evBoxOk 6 ⟨618, 619, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_86 :
    m8b_14a_evBoxOk 6 ⟨619, 620, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_87 :
    m8b_14a_evBoxOk 6 ⟨620, 621, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_88 :
    m8b_14a_evBoxOk 6 ⟨621, 622, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_89 :
    m8b_14a_evBoxOk 6 ⟨622, 623, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_90 :
    m8b_14a_evBoxOk 6 ⟨623, 624, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_91 :
    m8b_14a_evBoxOk 6 ⟨624, 625, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_92 :
    m8b_14a_evBoxOk 6 ⟨625, 626, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_93 :
    m8b_14a_evBoxOk 6 ⟨626, 627, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_94 :
    m8b_14a_evBoxOk 6 ⟨627, 628, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_95 :
    m8b_14a_evBoxOk 6 ⟨628, 629, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_96 :
    m8b_14a_evBoxOk 6 ⟨629, 630, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_97 :
    m8b_14a_evBoxOk 6 ⟨630, 631, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_98 :
    m8b_14a_evBoxOk 6 ⟨631, 632, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_99 :
    m8b_14a_evBoxOk 6 ⟨632, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_100 :
    m8b_14a_evBoxOk 6 ⟨633, 634, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_101 :
    m8b_14a_evBoxOk 6 ⟨634, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_102 :
    m8b_14a_evBoxOk 6 ⟨635, 636, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_103 :
    m8b_14a_evBoxOk 6 ⟨636, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_104 :
    m8b_14a_evBoxOk 6 ⟨637, 638, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_105 :
    m8b_14a_evBoxOk 6 ⟨638, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_106 :
    m8b_14a_evBoxOk 6 ⟨639, 640, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_107 :
    m8b_14a_evBoxOk 6 ⟨640, 641, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_108 :
    m8b_14a_evBoxOk 6 ⟨641, 642, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_109 :
    m8b_14a_evBoxOk 6 ⟨642, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_110 :
    m8b_14a_evBoxOk 6 ⟨643, 644, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_111 :
    m8b_14a_evBoxOk 6 ⟨322, 323, 32, 19, 7, 2⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_112 :
    m8b_14a_evBoxOk 6 ⟨323, 324, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_113 :
    m8b_14a_evBoxOk 6 ⟨324, 325, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_114 :
    m8b_14a_evBoxOk 6 ⟨325, 326, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_115 :
    m8b_14a_evBoxOk 6 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_116 :
    m8b_14a_evBoxOk 6 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_117 :
    m8b_14a_evBoxOk 6 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_118 :
    m8b_14a_evBoxOk 6 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_119 :
    m8b_14a_evBoxOk 6 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_120 :
    m8b_14a_evBoxOk 6 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_121 :
    m8b_14a_evBoxOk 6 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_122 :
    m8b_14a_evBoxOk 6 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_123 :
    m8b_14a_evBoxOk 6 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_124 :
    m8b_14a_evBoxOk 6 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_125 :
    m8b_14a_evBoxOk 6 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_126 :
    m8b_14a_evBoxOk 6 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_127 :
    m8b_14a_evBoxOk 6 ⟨338, 339, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_128 :
    m8b_14a_evBoxOk 6 ⟨339, 340, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_129 :
    m8b_14a_evBoxOk 6 ⟨340, 341, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_130 :
    m8b_14a_evBoxOk 6 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_131 :
    m8b_14a_evBoxOk 6 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_132 :
    m8b_14a_evBoxOk 6 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_133 :
    m8b_14a_evBoxOk 6 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_134 :
    m8b_14a_evBoxOk 6 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_135 :
    m8b_14a_evBoxOk 6 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_136 :
    m8b_14a_evBoxOk 6 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_137 :
    m8b_14a_evBoxOk 6 ⟨348, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_138 :
    m8b_14a_evBoxOk 6 ⟨349, 350, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_139 :
    m8b_14a_evBoxOk 6 ⟨350, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_140 :
    m8b_14a_evBoxOk 6 ⟨351, 352, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_141 :
    m8b_14a_evBoxOk 6 ⟨352, 353, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_142 :
    m8b_14a_evBoxOk 6 ⟨353, 354, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_143 :
    m8b_14a_evBoxOk 6 ⟨354, 355, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_144 :
    m8b_14a_evBoxOk 6 ⟨355, 356, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_145 :
    m8b_14a_evBoxOk 6 ⟨178, 179, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_146 :
    m8b_14a_evBoxOk 6 ⟨179, 180, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_147 :
    m8b_14a_evBoxOk 6 ⟨180, 181, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_148 :
    m8b_14a_evBoxOk 6 ⟨181, 182, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_149 :
    m8b_14a_evBoxOk 6 ⟨182, 183, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_150 :
    m8b_14a_evBoxOk 6 ⟨183, 184, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_151 :
    m8b_14a_evBoxOk 6 ⟨184, 185, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_152 :
    m8b_14a_evBoxOk 6 ⟨185, 186, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_153 :
    m8b_14a_evBoxOk 6 ⟨186, 187, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_154 :
    m8b_14a_evBoxOk 6 ⟨187, 188, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_155 :
    m8b_14a_evBoxOk 6 ⟨188, 189, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_156 :
    m8b_14a_evBoxOk 6 ⟨189, 190, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_157 :
    m8b_14a_evBoxOk 6 ⟨190, 191, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_158 :
    m8b_14a_evBoxOk 6 ⟨191, 192, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_159 :
    m8b_14a_evBoxOk 6 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_160 :
    m8b_14a_evBoxOk 6 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_161 :
    m8b_14a_evBoxOk 6 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_162 :
    m8b_14a_evBoxOk 6 ⟨195, 196, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_163 :
    m8b_14a_evBoxOk 6 ⟨196, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_164 :
    m8b_14a_evBoxOk 6 ⟨197, 198, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_165 :
    m8b_14a_evBoxOk 6 ⟨198, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_166 :
    m8b_14a_evBoxOk 6 ⟨199, 200, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_167 :
    m8b_14a_evBoxOk 6 ⟨200, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_168 :
    m8b_14a_evBoxOk 6 ⟨201, 202, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_169 :
    m8b_14a_evBoxOk 6 ⟨202, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_170 :
    m8b_14a_evBoxOk 6 ⟨203, 204, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_171 :
    m8b_14a_evBoxOk 6 ⟨204, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_172 :
    m8b_14a_evBoxOk 6 ⟨205, 206, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_173 :
    m8b_14a_evBoxOk 6 ⟨206, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_174 :
    m8b_14a_evBoxOk 6 ⟨207, 208, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_175 :
    m8b_14a_evBoxOk 6 ⟨208, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_176 :
    m8b_14a_evBoxOk 6 ⟨209, 210, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_177 :
    m8b_14a_evBoxOk 6 ⟨210, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_178 :
    m8b_14a_evBoxOk 6 ⟨211, 212, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_179 :
    m8b_14a_evBoxOk 6 ⟨212, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_180 :
    m8b_14a_evBoxOk 6 ⟨213, 214, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_181 :
    m8b_14a_evBoxOk 6 ⟨214, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_182 :
    m8b_14a_evBoxOk 6 ⟨215, 216, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_183 :
    m8b_14a_evBoxOk 6 ⟨216, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_184 :
    m8b_14a_evBoxOk 6 ⟨217, 219, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_185 :
    m8b_14a_evBoxOk 6 ⟨219, 221, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_186 :
    m8b_14a_evBoxOk 6 ⟨221, 223, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_187 :
    m8b_14a_evBoxOk 6 ⟨223, 225, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_188 :
    m8b_14a_evBoxOk 6 ⟨225, 227, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_189 :
    m8b_14a_evBoxOk 6 ⟨227, 229, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_190 :
    m8b_14a_evBoxOk 6 ⟨229, 231, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_191 :
    m8b_14a_evBoxOk 6 ⟨231, 233, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_192 :
    m8b_14a_evBoxOk 6 ⟨233, 235, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_193 :
    m8b_14a_evBoxOk 6 ⟨235, 237, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_194 :
    m8b_14a_evBoxOk 6 ⟨237, 239, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_195 :
    m8b_14a_evBoxOk 6 ⟨239, 241, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_196 :
    m8b_14a_evBoxOk 6 ⟨241, 243, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_197 :
    m8b_14a_evBoxOk 6 ⟨243, 245, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_198 :
    m8b_14a_evBoxOk 6 ⟨245, 247, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_199 :
    m8b_14a_evBoxOk 6 ⟨247, 249, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_200 :
    m8b_14a_evBoxOk 6 ⟨249, 251, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_201 :
    m8b_14a_evBoxOk 6 ⟨251, 253, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_202 :
    m8b_14a_evBoxOk 6 ⟨253, 255, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_203 :
    m8b_14a_evBoxOk 6 ⟨255, 257, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_204 :
    m8b_14a_evBoxOk 6 ⟨257, 259, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_205 :
    m8b_14a_evBoxOk 6 ⟨259, 261, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_206 :
    m8b_14a_evBoxOk 6 ⟨261, 265, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_207 :
    m8b_14a_evBoxOk 6 ⟨265, 269, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_208 :
    m8b_14a_evBoxOk 6 ⟨269, 273, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_209 :
    m8b_14a_evBoxOk 6 ⟨273, 277, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_210 :
    m8b_14a_evBoxOk 6 ⟨277, 281, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_211 :
    m8b_14a_evBoxOk 6 ⟨281, 285, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_212 :
    m8b_14a_evBoxOk 6 ⟨285, 289, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_213 :
    m8b_14a_evBoxOk 6 ⟨289, 293, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_214 :
    m8b_14a_evBoxOk 6 ⟨293, 297, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_215 :
    m8b_14a_evBoxOk 6 ⟨297, 301, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_216 :
    m8b_14a_evBoxOk 6 ⟨301, 305, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_217 :
    m8b_14a_evBoxOk 6 ⟨305, 309, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_218 :
    m8b_14a_evBoxOk 6 ⟨309, 313, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_219 :
    m8b_14a_evBoxOk 6 ⟨313, 317, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_220 :
    m8b_14a_evBoxOk 6 ⟨317, 321, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_221 :
    m8b_14a_evBoxOk 6 ⟨321, 325, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_222 :
    m8b_14a_evBoxOk 6 ⟨325, 329, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_223 :
    m8b_14a_evBoxOk 6 ⟨329, 333, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_224 :
    m8b_14a_evBoxOk 6 ⟨333, 337, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_225 :
    m8b_14a_evBoxOk 6 ⟨337, 341, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_226 :
    m8b_14a_evBoxOk 6 ⟨341, 349, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_227 :
    m8b_14a_evBoxOk 6 ⟨349, 357, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_228 :
    m8b_14a_evBoxOk 6 ⟨357, 365, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_229 :
    m8b_14a_evBoxOk 6 ⟨365, 373, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_230 :
    m8b_14a_evBoxOk 6 ⟨373, 381, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_231 :
    m8b_14a_evBoxOk 6 ⟨381, 389, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_232 :
    m8b_14a_evBoxOk 6 ⟨389, 397, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_233 :
    m8b_14a_evBoxOk 6 ⟨397, 405, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_234 :
    m8b_14a_evBoxOk 6 ⟨405, 413, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_235 :
    m8b_14a_evBoxOk 6 ⟨413, 421, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_236 :
    m8b_14a_evBoxOk 6 ⟨421, 429, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_237 :
    m8b_14a_evBoxOk 6 ⟨429, 437, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_238 :
    m8b_14a_evBoxOk 6 ⟨437, 445, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_239 :
    m8b_14a_evBoxOk 6 ⟨445, 453, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_240 :
    m8b_14a_evBoxOk 6 ⟨453, 461, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_241 :
    m8b_14a_evBoxOk 6 ⟨461, 469, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_242 :
    m8b_14a_evBoxOk 6 ⟨469, 477, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_243 :
    m8b_14a_evBoxOk 6 ⟨477, 485, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_244 :
    m8b_14a_evBoxOk 6 ⟨485, 493, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_245 :
    m8b_14a_evBoxOk 6 ⟨493, 501, 16, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_246 :
    m8b_14a_evBoxOk 6 ⟨501, 517, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_247 :
    m8b_14a_evBoxOk 6 ⟨517, 533, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_248 :
    m8b_14a_evBoxOk 6 ⟨533, 549, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_249 :
    m8b_14a_evBoxOk 6 ⟨549, 565, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_250 :
    m8b_14a_evBoxOk 6 ⟨565, 581, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_251 :
    m8b_14a_evBoxOk 6 ⟨581, 597, 16, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_252 :
    m8b_14a_evBoxOk 6 ⟨597, 613, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_253 :
    m8b_14a_evBoxOk 6 ⟨613, 629, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_254 :
    m8b_14a_evBoxOk 6 ⟨629, 645, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_255 :
    m8b_14a_evBoxOk 6 ⟨645, 661, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_256 :
    m8b_14a_evBoxOk 6 ⟨661, 677, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_257 :
    m8b_14a_evBoxOk 6 ⟨677, 693, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_258 :
    m8b_14a_evBoxOk 6 ⟨693, 709, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_259 :
    m8b_14a_evBoxOk 6 ⟨709, 725, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_260 :
    m8b_14a_evBoxOk 6 ⟨725, 741, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_261 :
    m8b_14a_evBoxOk 6 ⟨741, 768, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m8b_14a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_14a_m11 m8b_14a_m12 m8b_14a_m22
      m8b_14a_m11Col m8b_14a_m12Col m8b_14a_m22Col
      m8b_14a_hsI m8b_14a_hσI m8b_14a_heI
      6 48 1
      293 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_14a_m11 m8b_14a_m12 m8b_14a_m22
      m8b_14a_m11Col m8b_14a_m12Col m8b_14a_m22Col
      m8b_14a_hsI m8b_14a_hσI m8b_14a_heI
      6 48 1
      7 1 (m8b_14a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_59 <|
  hr
private theorem m8b_14a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_14a_m11 m8b_14a_m12 m8b_14a_m22
      m8b_14a_m11Col m8b_14a_m12Col m8b_14a_m22Col
      m8b_14a_hsI m8b_14a_hσI m8b_14a_heI
      6 48 1
      331 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_14a_m11 m8b_14a_m12 m8b_14a_m22
      m8b_14a_m11Col m8b_14a_m12Col m8b_14a_m22Col
      m8b_14a_hsI m8b_14a_hσI m8b_14a_heI
      6 48 1
      293 32 (m8b_14a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_119 <|
  hr
private theorem m8b_14a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_14a_m11 m8b_14a_m12 m8b_14a_m22
      m8b_14a_m11Col m8b_14a_m12Col m8b_14a_m22Col
      m8b_14a_hsI m8b_14a_hσI m8b_14a_heI
      6 48 1
      213 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_14a_m11 m8b_14a_m12 m8b_14a_m22
      m8b_14a_m11Col m8b_14a_m12Col m8b_14a_m22Col
      m8b_14a_hsI m8b_14a_hσI m8b_14a_heI
      6 48 1
      331 32 (m8b_14a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_179 <|
  hr
private theorem m8b_14a_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_14a_m11 m8b_14a_m12 m8b_14a_m22
      m8b_14a_m11Col m8b_14a_m12Col m8b_14a_m22Col
      m8b_14a_hsI m8b_14a_hσI m8b_14a_heI
      6 48 1
      453 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_14a_m11 m8b_14a_m12 m8b_14a_m22
      m8b_14a_m11Col m8b_14a_m12Col m8b_14a_m22Col
      m8b_14a_hsI m8b_14a_hσI m8b_14a_heI
      6 48 1
      213 16 (m8b_14a_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_239 <|
  hr
private theorem m8b_14a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_14a_m11 m8b_14a_m12 m8b_14a_m22
      m8b_14a_m11Col m8b_14a_m12Col m8b_14a_m22Col
      m8b_14a_hsI m8b_14a_hσI m8b_14a_heI
      6 48 1
      453 16 m8b_14a_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_14a_ev6_261 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8b_14a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_14a_m11 m8b_14a_m12 m8b_14a_m22
      m8b_14a_m11Col m8b_14a_m12Col m8b_14a_m22Col
      m8b_14a_hsI m8b_14a_hσI m8b_14a_heI
      6 48 1
      7 1 m8b_14a_ev6_boxes = true :=
  m8b_14a_ev6_ok_s0 <|
  m8b_14a_ev6_ok_s1 <|
  m8b_14a_ev6_ok_s2 <|
  m8b_14a_ev6_ok_s3 <|
  m8b_14a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
