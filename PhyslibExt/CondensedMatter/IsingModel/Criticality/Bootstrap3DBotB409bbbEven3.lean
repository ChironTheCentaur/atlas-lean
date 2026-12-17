/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409bbbCore

/-!
# Mixed Even Chunk 3 for `[0.5177,0.5184]x[1.36875,1.37]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b4_09bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_09bbb_ev6_0 :
    b4_09bbb_evBoxOk 6 ⟨896, 897, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_1 :
    b4_09bbb_evBoxOk 6 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_2 :
    b4_09bbb_evBoxOk 6 ⟨449, 450, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_3 :
    b4_09bbb_evBoxOk 6 ⟨450, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_4 :
    b4_09bbb_evBoxOk 6 ⟨451, 452, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_5 :
    b4_09bbb_evBoxOk 6 ⟨452, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_6 :
    b4_09bbb_evBoxOk 6 ⟨453, 454, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_7 :
    b4_09bbb_evBoxOk 6 ⟨454, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_8 :
    b4_09bbb_evBoxOk 6 ⟨455, 456, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_9 :
    b4_09bbb_evBoxOk 6 ⟨228, 229, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_10 :
    b4_09bbb_evBoxOk 6 ⟨229, 230, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_11 :
    b4_09bbb_evBoxOk 6 ⟨230, 231, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_12 :
    b4_09bbb_evBoxOk 6 ⟨231, 232, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_13 :
    b4_09bbb_evBoxOk 6 ⟨232, 233, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_14 :
    b4_09bbb_evBoxOk 6 ⟨233, 234, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_15 :
    b4_09bbb_evBoxOk 6 ⟨234, 235, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_16 :
    b4_09bbb_evBoxOk 6 ⟨235, 236, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_17 :
    b4_09bbb_evBoxOk 6 ⟨236, 237, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_18 :
    b4_09bbb_evBoxOk 6 ⟨237, 238, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_19 :
    b4_09bbb_evBoxOk 6 ⟨238, 239, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_20 :
    b4_09bbb_evBoxOk 6 ⟨239, 240, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_21 :
    b4_09bbb_evBoxOk 6 ⟨240, 241, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_22 :
    b4_09bbb_evBoxOk 6 ⟨241, 242, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_23 :
    b4_09bbb_evBoxOk 6 ⟨242, 243, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_24 :
    b4_09bbb_evBoxOk 6 ⟨243, 244, 32, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_25 :
    b4_09bbb_evBoxOk 6 ⟨122, 123, 16, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_26 :
    b4_09bbb_evBoxOk 6 ⟨123, 124, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_27 :
    b4_09bbb_evBoxOk 6 ⟨124, 125, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_28 :
    b4_09bbb_evBoxOk 6 ⟨125, 126, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_29 :
    b4_09bbb_evBoxOk 6 ⟨126, 127, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_30 :
    b4_09bbb_evBoxOk 6 ⟨127, 128, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_31 :
    b4_09bbb_evBoxOk 6 ⟨128, 129, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_32 :
    b4_09bbb_evBoxOk 6 ⟨129, 130, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_33 :
    b4_09bbb_evBoxOk 6 ⟨130, 131, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_34 :
    b4_09bbb_evBoxOk 6 ⟨131, 132, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_35 :
    b4_09bbb_evBoxOk 6 ⟨132, 133, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_36 :
    b4_09bbb_evBoxOk 6 ⟨133, 134, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_37 :
    b4_09bbb_evBoxOk 6 ⟨134, 135, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_38 :
    b4_09bbb_evBoxOk 6 ⟨135, 136, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_39 :
    b4_09bbb_evBoxOk 6 ⟨136, 137, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_40 :
    b4_09bbb_evBoxOk 6 ⟨137, 138, 16, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_41 :
    b4_09bbb_evBoxOk 6 ⟨138, 139, 16, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_42 :
    b4_09bbb_evBoxOk 6 ⟨278, 279, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_43 :
    b4_09bbb_evBoxOk 6 ⟨279, 280, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_44 :
    b4_09bbb_evBoxOk 6 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_45 :
    b4_09bbb_evBoxOk 6 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_46 :
    b4_09bbb_evBoxOk 6 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_47 :
    b4_09bbb_evBoxOk 6 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_48 :
    b4_09bbb_evBoxOk 6 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_49 :
    b4_09bbb_evBoxOk 6 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_50 :
    b4_09bbb_evBoxOk 6 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_51 :
    b4_09bbb_evBoxOk 6 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_52 :
    b4_09bbb_evBoxOk 6 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_53 :
    b4_09bbb_evBoxOk 6 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_54 :
    b4_09bbb_evBoxOk 6 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_55 :
    b4_09bbb_evBoxOk 6 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_56 :
    b4_09bbb_evBoxOk 6 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_57 :
    b4_09bbb_evBoxOk 6 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_58 :
    b4_09bbb_evBoxOk 6 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_59 :
    b4_09bbb_evBoxOk 6 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_60 :
    b4_09bbb_evBoxOk 6 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_61 :
    b4_09bbb_evBoxOk 6 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_62 :
    b4_09bbb_evBoxOk 6 ⟨298, 299, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_63 :
    b4_09bbb_evBoxOk 6 ⟨299, 300, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_64 :
    b4_09bbb_evBoxOk 6 ⟨300, 301, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_65 :
    b4_09bbb_evBoxOk 6 ⟨301, 302, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_66 :
    b4_09bbb_evBoxOk 6 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_67 :
    b4_09bbb_evBoxOk 6 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_68 :
    b4_09bbb_evBoxOk 6 ⟨606, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_69 :
    b4_09bbb_evBoxOk 6 ⟨607, 608, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_70 :
    b4_09bbb_evBoxOk 6 ⟨608, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_71 :
    b4_09bbb_evBoxOk 6 ⟨609, 610, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_72 :
    b4_09bbb_evBoxOk 6 ⟨610, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_73 :
    b4_09bbb_evBoxOk 6 ⟨611, 612, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_74 :
    b4_09bbb_evBoxOk 6 ⟨612, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_75 :
    b4_09bbb_evBoxOk 6 ⟨613, 614, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_76 :
    b4_09bbb_evBoxOk 6 ⟨614, 615, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_77 :
    b4_09bbb_evBoxOk 6 ⟨615, 616, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_78 :
    b4_09bbb_evBoxOk 6 ⟨616, 617, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_79 :
    b4_09bbb_evBoxOk 6 ⟨617, 618, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_80 :
    b4_09bbb_evBoxOk 6 ⟨618, 619, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_81 :
    b4_09bbb_evBoxOk 6 ⟨619, 620, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_82 :
    b4_09bbb_evBoxOk 6 ⟨620, 621, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_83 :
    b4_09bbb_evBoxOk 6 ⟨621, 622, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_84 :
    b4_09bbb_evBoxOk 6 ⟨622, 623, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_85 :
    b4_09bbb_evBoxOk 6 ⟨623, 624, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_86 :
    b4_09bbb_evBoxOk 6 ⟨624, 625, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_87 :
    b4_09bbb_evBoxOk 6 ⟨625, 626, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_88 :
    b4_09bbb_evBoxOk 6 ⟨626, 627, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_89 :
    b4_09bbb_evBoxOk 6 ⟨627, 628, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_90 :
    b4_09bbb_evBoxOk 6 ⟨628, 629, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_91 :
    b4_09bbb_evBoxOk 6 ⟨629, 630, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_92 :
    b4_09bbb_evBoxOk 6 ⟨630, 631, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_93 :
    b4_09bbb_evBoxOk 6 ⟨631, 632, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_94 :
    b4_09bbb_evBoxOk 6 ⟨632, 633, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_95 :
    b4_09bbb_evBoxOk 6 ⟨633, 634, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_96 :
    b4_09bbb_evBoxOk 6 ⟨634, 635, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_97 :
    b4_09bbb_evBoxOk 6 ⟨635, 636, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_98 :
    b4_09bbb_evBoxOk 6 ⟨636, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_99 :
    b4_09bbb_evBoxOk 6 ⟨637, 638, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_100 :
    b4_09bbb_evBoxOk 6 ⟨638, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_101 :
    b4_09bbb_evBoxOk 6 ⟨639, 640, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_102 :
    b4_09bbb_evBoxOk 6 ⟨640, 641, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_103 :
    b4_09bbb_evBoxOk 6 ⟨641, 642, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_104 :
    b4_09bbb_evBoxOk 6 ⟨642, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_105 :
    b4_09bbb_evBoxOk 6 ⟨643, 644, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_106 :
    b4_09bbb_evBoxOk 6 ⟨644, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_107 :
    b4_09bbb_evBoxOk 6 ⟨645, 646, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_108 :
    b4_09bbb_evBoxOk 6 ⟨646, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_109 :
    b4_09bbb_evBoxOk 6 ⟨647, 648, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_110 :
    b4_09bbb_evBoxOk 6 ⟨324, 325, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_111 :
    b4_09bbb_evBoxOk 6 ⟨325, 326, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_112 :
    b4_09bbb_evBoxOk 6 ⟨326, 327, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_113 :
    b4_09bbb_evBoxOk 6 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_114 :
    b4_09bbb_evBoxOk 6 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_115 :
    b4_09bbb_evBoxOk 6 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_116 :
    b4_09bbb_evBoxOk 6 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_117 :
    b4_09bbb_evBoxOk 6 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_118 :
    b4_09bbb_evBoxOk 6 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_119 :
    b4_09bbb_evBoxOk 6 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_120 :
    b4_09bbb_evBoxOk 6 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_121 :
    b4_09bbb_evBoxOk 6 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_122 :
    b4_09bbb_evBoxOk 6 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_123 :
    b4_09bbb_evBoxOk 6 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_124 :
    b4_09bbb_evBoxOk 6 ⟨338, 339, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_125 :
    b4_09bbb_evBoxOk 6 ⟨339, 340, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_126 :
    b4_09bbb_evBoxOk 6 ⟨340, 341, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_127 :
    b4_09bbb_evBoxOk 6 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_128 :
    b4_09bbb_evBoxOk 6 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_129 :
    b4_09bbb_evBoxOk 6 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_130 :
    b4_09bbb_evBoxOk 6 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_131 :
    b4_09bbb_evBoxOk 6 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_132 :
    b4_09bbb_evBoxOk 6 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_133 :
    b4_09bbb_evBoxOk 6 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_134 :
    b4_09bbb_evBoxOk 6 ⟨348, 349, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_135 :
    b4_09bbb_evBoxOk 6 ⟨349, 350, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_136 :
    b4_09bbb_evBoxOk 6 ⟨350, 351, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_137 :
    b4_09bbb_evBoxOk 6 ⟨351, 352, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_138 :
    b4_09bbb_evBoxOk 6 ⟨352, 353, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_139 :
    b4_09bbb_evBoxOk 6 ⟨353, 354, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_140 :
    b4_09bbb_evBoxOk 6 ⟨177, 178, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_141 :
    b4_09bbb_evBoxOk 6 ⟨178, 179, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_142 :
    b4_09bbb_evBoxOk 6 ⟨179, 180, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_143 :
    b4_09bbb_evBoxOk 6 ⟨180, 181, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_144 :
    b4_09bbb_evBoxOk 6 ⟨181, 182, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_145 :
    b4_09bbb_evBoxOk 6 ⟨182, 183, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_146 :
    b4_09bbb_evBoxOk 6 ⟨183, 184, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_147 :
    b4_09bbb_evBoxOk 6 ⟨184, 185, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_148 :
    b4_09bbb_evBoxOk 6 ⟨185, 186, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_149 :
    b4_09bbb_evBoxOk 6 ⟨186, 187, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_150 :
    b4_09bbb_evBoxOk 6 ⟨187, 188, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_151 :
    b4_09bbb_evBoxOk 6 ⟨188, 189, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_152 :
    b4_09bbb_evBoxOk 6 ⟨189, 190, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_153 :
    b4_09bbb_evBoxOk 6 ⟨190, 191, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_154 :
    b4_09bbb_evBoxOk 6 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_155 :
    b4_09bbb_evBoxOk 6 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_156 :
    b4_09bbb_evBoxOk 6 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_157 :
    b4_09bbb_evBoxOk 6 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_158 :
    b4_09bbb_evBoxOk 6 ⟨195, 196, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_159 :
    b4_09bbb_evBoxOk 6 ⟨196, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_160 :
    b4_09bbb_evBoxOk 6 ⟨197, 198, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_161 :
    b4_09bbb_evBoxOk 6 ⟨198, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_162 :
    b4_09bbb_evBoxOk 6 ⟨199, 200, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_163 :
    b4_09bbb_evBoxOk 6 ⟨200, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_164 :
    b4_09bbb_evBoxOk 6 ⟨201, 202, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_165 :
    b4_09bbb_evBoxOk 6 ⟨202, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_166 :
    b4_09bbb_evBoxOk 6 ⟨203, 204, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_167 :
    b4_09bbb_evBoxOk 6 ⟨204, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_168 :
    b4_09bbb_evBoxOk 6 ⟨205, 206, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_169 :
    b4_09bbb_evBoxOk 6 ⟨206, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_170 :
    b4_09bbb_evBoxOk 6 ⟨207, 208, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_171 :
    b4_09bbb_evBoxOk 6 ⟨208, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_172 :
    b4_09bbb_evBoxOk 6 ⟨209, 210, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_173 :
    b4_09bbb_evBoxOk 6 ⟨210, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_174 :
    b4_09bbb_evBoxOk 6 ⟨211, 212, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_175 :
    b4_09bbb_evBoxOk 6 ⟨212, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_176 :
    b4_09bbb_evBoxOk 6 ⟨213, 214, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_177 :
    b4_09bbb_evBoxOk 6 ⟨214, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_178 :
    b4_09bbb_evBoxOk 6 ⟨215, 216, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_179 :
    b4_09bbb_evBoxOk 6 ⟨216, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_180 :
    b4_09bbb_evBoxOk 6 ⟨217, 218, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_181 :
    b4_09bbb_evBoxOk 6 ⟨218, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_182 :
    b4_09bbb_evBoxOk 6 ⟨219, 220, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_183 :
    b4_09bbb_evBoxOk 6 ⟨110, 111, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_184 :
    b4_09bbb_evBoxOk 6 ⟨111, 112, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_185 :
    b4_09bbb_evBoxOk 6 ⟨112, 113, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_186 :
    b4_09bbb_evBoxOk 6 ⟨113, 114, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_187 :
    b4_09bbb_evBoxOk 6 ⟨114, 115, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_188 :
    b4_09bbb_evBoxOk 6 ⟨115, 116, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_189 :
    b4_09bbb_evBoxOk 6 ⟨116, 117, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_190 :
    b4_09bbb_evBoxOk 6 ⟨117, 118, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_191 :
    b4_09bbb_evBoxOk 6 ⟨118, 119, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_192 :
    b4_09bbb_evBoxOk 6 ⟨119, 120, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_193 :
    b4_09bbb_evBoxOk 6 ⟨120, 121, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_194 :
    b4_09bbb_evBoxOk 6 ⟨121, 122, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_195 :
    b4_09bbb_evBoxOk 6 ⟨122, 123, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_196 :
    b4_09bbb_evBoxOk 6 ⟨123, 124, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_197 :
    b4_09bbb_evBoxOk 6 ⟨124, 125, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_198 :
    b4_09bbb_evBoxOk 6 ⟨125, 126, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_199 :
    b4_09bbb_evBoxOk 6 ⟨126, 127, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_200 :
    b4_09bbb_evBoxOk 6 ⟨127, 128, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_201 :
    b4_09bbb_evBoxOk 6 ⟨128, 129, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_202 :
    b4_09bbb_evBoxOk 6 ⟨129, 130, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_203 :
    b4_09bbb_evBoxOk 6 ⟨130, 131, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_204 :
    b4_09bbb_evBoxOk 6 ⟨131, 132, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_205 :
    b4_09bbb_evBoxOk 6 ⟨132, 133, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_206 :
    b4_09bbb_evBoxOk 6 ⟨133, 135, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_207 :
    b4_09bbb_evBoxOk 6 ⟨135, 137, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_208 :
    b4_09bbb_evBoxOk 6 ⟨137, 139, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_209 :
    b4_09bbb_evBoxOk 6 ⟨139, 141, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_210 :
    b4_09bbb_evBoxOk 6 ⟨141, 143, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_211 :
    b4_09bbb_evBoxOk 6 ⟨143, 145, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_212 :
    b4_09bbb_evBoxOk 6 ⟨145, 147, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_213 :
    b4_09bbb_evBoxOk 6 ⟨147, 149, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_214 :
    b4_09bbb_evBoxOk 6 ⟨149, 151, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_215 :
    b4_09bbb_evBoxOk 6 ⟨151, 153, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_216 :
    b4_09bbb_evBoxOk 6 ⟨153, 155, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_217 :
    b4_09bbb_evBoxOk 6 ⟨155, 157, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_218 :
    b4_09bbb_evBoxOk 6 ⟨157, 159, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_219 :
    b4_09bbb_evBoxOk 6 ⟨159, 161, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_220 :
    b4_09bbb_evBoxOk 6 ⟨161, 163, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_221 :
    b4_09bbb_evBoxOk 6 ⟨163, 165, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_222 :
    b4_09bbb_evBoxOk 6 ⟨165, 167, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_223 :
    b4_09bbb_evBoxOk 6 ⟨167, 169, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_224 :
    b4_09bbb_evBoxOk 6 ⟨169, 171, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_225 :
    b4_09bbb_evBoxOk 6 ⟨171, 173, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_226 :
    b4_09bbb_evBoxOk 6 ⟨173, 177, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_227 :
    b4_09bbb_evBoxOk 6 ⟨177, 181, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_228 :
    b4_09bbb_evBoxOk 6 ⟨181, 185, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_229 :
    b4_09bbb_evBoxOk 6 ⟨185, 189, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_230 :
    b4_09bbb_evBoxOk 6 ⟨189, 193, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_231 :
    b4_09bbb_evBoxOk 6 ⟨193, 197, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_232 :
    b4_09bbb_evBoxOk 6 ⟨197, 201, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_233 :
    b4_09bbb_evBoxOk 6 ⟨201, 205, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_234 :
    b4_09bbb_evBoxOk 6 ⟨205, 209, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_235 :
    b4_09bbb_evBoxOk 6 ⟨209, 213, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_236 :
    b4_09bbb_evBoxOk 6 ⟨213, 217, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_237 :
    b4_09bbb_evBoxOk 6 ⟨217, 221, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_238 :
    b4_09bbb_evBoxOk 6 ⟨221, 225, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_239 :
    b4_09bbb_evBoxOk 6 ⟨225, 229, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_240 :
    b4_09bbb_evBoxOk 6 ⟨229, 233, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_241 :
    b4_09bbb_evBoxOk 6 ⟨233, 237, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_242 :
    b4_09bbb_evBoxOk 6 ⟨237, 241, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_243 :
    b4_09bbb_evBoxOk 6 ⟨241, 245, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_244 :
    b4_09bbb_evBoxOk 6 ⟨245, 249, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_245 :
    b4_09bbb_evBoxOk 6 ⟨249, 253, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_246 :
    b4_09bbb_evBoxOk 6 ⟨253, 261, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_247 :
    b4_09bbb_evBoxOk 6 ⟨261, 269, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_248 :
    b4_09bbb_evBoxOk 6 ⟨269, 277, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_249 :
    b4_09bbb_evBoxOk 6 ⟨277, 285, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_250 :
    b4_09bbb_evBoxOk 6 ⟨285, 293, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_251 :
    b4_09bbb_evBoxOk 6 ⟨293, 301, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_252 :
    b4_09bbb_evBoxOk 6 ⟨301, 309, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_253 :
    b4_09bbb_evBoxOk 6 ⟨309, 317, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_254 :
    b4_09bbb_evBoxOk 6 ⟨317, 325, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_255 :
    b4_09bbb_evBoxOk 6 ⟨325, 333, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_256 :
    b4_09bbb_evBoxOk 6 ⟨333, 341, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_257 :
    b4_09bbb_evBoxOk 6 ⟨341, 349, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_258 :
    b4_09bbb_evBoxOk 6 ⟨349, 357, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_259 :
    b4_09bbb_evBoxOk 6 ⟨357, 365, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_260 :
    b4_09bbb_evBoxOk 6 ⟨365, 373, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_261 :
    b4_09bbb_evBoxOk 6 ⟨373, 384, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_09bbb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bbb_m11 b4_09bbb_m12 b4_09bbb_m22
      b4_09bbb_m11Col b4_09bbb_m12Col b4_09bbb_m22Col
      b4_09bbb_hsI b4_09bbb_hσI b4_09bbb_heI
      6 48 1
      296 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bbb_m11 b4_09bbb_m12 b4_09bbb_m22
      b4_09bbb_m11Col b4_09bbb_m12Col b4_09bbb_m22Col
      b4_09bbb_hsI b4_09bbb_hσI b4_09bbb_heI
      6 48 1
      7 1 (b4_09bbb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_59 <|
  hr
private theorem b4_09bbb_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bbb_m11 b4_09bbb_m12 b4_09bbb_m22
      b4_09bbb_m11Col b4_09bbb_m12Col b4_09bbb_m22Col
      b4_09bbb_hsI b4_09bbb_hσI b4_09bbb_heI
      6 48 1
      334 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bbb_m11 b4_09bbb_m12 b4_09bbb_m22
      b4_09bbb_m11Col b4_09bbb_m12Col b4_09bbb_m22Col
      b4_09bbb_hsI b4_09bbb_hσI b4_09bbb_heI
      6 48 1
      296 32 (b4_09bbb_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_119 <|
  hr
private theorem b4_09bbb_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bbb_m11 b4_09bbb_m12 b4_09bbb_m22
      b4_09bbb_m11Col b4_09bbb_m12Col b4_09bbb_m22Col
      b4_09bbb_hsI b4_09bbb_hσI b4_09bbb_heI
      6 48 1
      217 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bbb_m11 b4_09bbb_m12 b4_09bbb_m22
      b4_09bbb_m11Col b4_09bbb_m12Col b4_09bbb_m22Col
      b4_09bbb_hsI b4_09bbb_hσI b4_09bbb_heI
      6 48 1
      334 32 (b4_09bbb_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_179 <|
  hr
private theorem b4_09bbb_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bbb_m11 b4_09bbb_m12 b4_09bbb_m22
      b4_09bbb_m11Col b4_09bbb_m12Col b4_09bbb_m22Col
      b4_09bbb_hsI b4_09bbb_hσI b4_09bbb_heI
      6 48 1
      229 8 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bbb_m11 b4_09bbb_m12 b4_09bbb_m22
      b4_09bbb_m11Col b4_09bbb_m12Col b4_09bbb_m22Col
      b4_09bbb_hsI b4_09bbb_hσI b4_09bbb_heI
      6 48 1
      217 16 (b4_09bbb_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_239 <|
  hr
private theorem b4_09bbb_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bbb_m11 b4_09bbb_m12 b4_09bbb_m22
      b4_09bbb_m11Col b4_09bbb_m12Col b4_09bbb_m22Col
      b4_09bbb_hsI b4_09bbb_hσI b4_09bbb_heI
      6 48 1
      229 8 b4_09bbb_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_09bbb_ev6_261 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b4_09bbb_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09bbb_m11 b4_09bbb_m12 b4_09bbb_m22
      b4_09bbb_m11Col b4_09bbb_m12Col b4_09bbb_m22Col
      b4_09bbb_hsI b4_09bbb_hσI b4_09bbb_heI
      6 48 1
      7 1 b4_09bbb_ev6_boxes = true :=
  b4_09bbb_ev6_ok_s0 <|
  b4_09bbb_ev6_ok_s1 <|
  b4_09bbb_ev6_ok_s2 <|
  b4_09bbb_ev6_ok_s3 <|
  b4_09bbb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
