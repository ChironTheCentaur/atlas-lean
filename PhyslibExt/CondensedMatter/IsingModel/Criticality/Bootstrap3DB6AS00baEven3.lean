/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00baCore

/-!
# Mixed Even Chunk 3 for `[0.51805,0.518225]x[1.392,1.3925]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6as_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6as_00ba_ev6_0 :
    b6as_00ba_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_1 :
    b6as_00ba_evBoxOk 6 ⟨1793, 1794, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_2 :
    b6as_00ba_evBoxOk 6 ⟨897, 898, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_3 :
    b6as_00ba_evBoxOk 6 ⟨898, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_4 :
    b6as_00ba_evBoxOk 6 ⟨899, 900, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_5 :
    b6as_00ba_evBoxOk 6 ⟨900, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_6 :
    b6as_00ba_evBoxOk 6 ⟨901, 902, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_7 :
    b6as_00ba_evBoxOk 6 ⟨451, 452, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_8 :
    b6as_00ba_evBoxOk 6 ⟨452, 453, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_9 :
    b6as_00ba_evBoxOk 6 ⟨453, 454, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_10 :
    b6as_00ba_evBoxOk 6 ⟨454, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_11 :
    b6as_00ba_evBoxOk 6 ⟨455, 456, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_12 :
    b6as_00ba_evBoxOk 6 ⟨456, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_13 :
    b6as_00ba_evBoxOk 6 ⟨457, 458, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_14 :
    b6as_00ba_evBoxOk 6 ⟨229, 230, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_15 :
    b6as_00ba_evBoxOk 6 ⟨230, 231, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_16 :
    b6as_00ba_evBoxOk 6 ⟨231, 232, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_17 :
    b6as_00ba_evBoxOk 6 ⟨232, 233, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_18 :
    b6as_00ba_evBoxOk 6 ⟨233, 234, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_19 :
    b6as_00ba_evBoxOk 6 ⟨234, 235, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_20 :
    b6as_00ba_evBoxOk 6 ⟨235, 236, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_21 :
    b6as_00ba_evBoxOk 6 ⟨236, 237, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_22 :
    b6as_00ba_evBoxOk 6 ⟨237, 238, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_23 :
    b6as_00ba_evBoxOk 6 ⟨238, 239, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_24 :
    b6as_00ba_evBoxOk 6 ⟨239, 240, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_25 :
    b6as_00ba_evBoxOk 6 ⟨240, 241, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_26 :
    b6as_00ba_evBoxOk 6 ⟨241, 242, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_27 :
    b6as_00ba_evBoxOk 6 ⟨242, 243, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_28 :
    b6as_00ba_evBoxOk 6 ⟨243, 244, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_29 :
    b6as_00ba_evBoxOk 6 ⟨244, 245, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_30 :
    b6as_00ba_evBoxOk 6 ⟨245, 246, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_31 :
    b6as_00ba_evBoxOk 6 ⟨246, 247, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_32 :
    b6as_00ba_evBoxOk 6 ⟨247, 248, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_33 :
    b6as_00ba_evBoxOk 6 ⟨248, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_34 :
    b6as_00ba_evBoxOk 6 ⟨249, 250, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_35 :
    b6as_00ba_evBoxOk 6 ⟨250, 251, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_36 :
    b6as_00ba_evBoxOk 6 ⟨251, 252, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_37 :
    b6as_00ba_evBoxOk 6 ⟨252, 253, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_38 :
    b6as_00ba_evBoxOk 6 ⟨253, 254, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_39 :
    b6as_00ba_evBoxOk 6 ⟨254, 255, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_40 :
    b6as_00ba_evBoxOk 6 ⟨255, 256, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_41 :
    b6as_00ba_evBoxOk 6 ⟨256, 257, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_42 :
    b6as_00ba_evBoxOk 6 ⟨257, 258, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_43 :
    b6as_00ba_evBoxOk 6 ⟨258, 259, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_44 :
    b6as_00ba_evBoxOk 6 ⟨518, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_45 :
    b6as_00ba_evBoxOk 6 ⟨519, 520, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_46 :
    b6as_00ba_evBoxOk 6 ⟨520, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_47 :
    b6as_00ba_evBoxOk 6 ⟨521, 522, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_48 :
    b6as_00ba_evBoxOk 6 ⟨522, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_49 :
    b6as_00ba_evBoxOk 6 ⟨523, 524, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_50 :
    b6as_00ba_evBoxOk 6 ⟨524, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_51 :
    b6as_00ba_evBoxOk 6 ⟨525, 526, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_52 :
    b6as_00ba_evBoxOk 6 ⟨526, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_53 :
    b6as_00ba_evBoxOk 6 ⟨527, 528, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_54 :
    b6as_00ba_evBoxOk 6 ⟨528, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_55 :
    b6as_00ba_evBoxOk 6 ⟨529, 530, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_56 :
    b6as_00ba_evBoxOk 6 ⟨530, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_57 :
    b6as_00ba_evBoxOk 6 ⟨531, 532, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_58 :
    b6as_00ba_evBoxOk 6 ⟨532, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_59 :
    b6as_00ba_evBoxOk 6 ⟨533, 534, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_60 :
    b6as_00ba_evBoxOk 6 ⟨534, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_61 :
    b6as_00ba_evBoxOk 6 ⟨535, 536, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_62 :
    b6as_00ba_evBoxOk 6 ⟨536, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_63 :
    b6as_00ba_evBoxOk 6 ⟨537, 538, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_64 :
    b6as_00ba_evBoxOk 6 ⟨538, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_65 :
    b6as_00ba_evBoxOk 6 ⟨539, 540, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_66 :
    b6as_00ba_evBoxOk 6 ⟨540, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_67 :
    b6as_00ba_evBoxOk 6 ⟨541, 542, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_68 :
    b6as_00ba_evBoxOk 6 ⟨542, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_69 :
    b6as_00ba_evBoxOk 6 ⟨543, 544, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_70 :
    b6as_00ba_evBoxOk 6 ⟨544, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_71 :
    b6as_00ba_evBoxOk 6 ⟨545, 546, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_72 :
    b6as_00ba_evBoxOk 6 ⟨546, 547, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_73 :
    b6as_00ba_evBoxOk 6 ⟨547, 548, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_74 :
    b6as_00ba_evBoxOk 6 ⟨274, 275, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_75 :
    b6as_00ba_evBoxOk 6 ⟨275, 276, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_76 :
    b6as_00ba_evBoxOk 6 ⟨276, 277, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_77 :
    b6as_00ba_evBoxOk 6 ⟨277, 278, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_78 :
    b6as_00ba_evBoxOk 6 ⟨278, 279, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_79 :
    b6as_00ba_evBoxOk 6 ⟨279, 280, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_80 :
    b6as_00ba_evBoxOk 6 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_81 :
    b6as_00ba_evBoxOk 6 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_82 :
    b6as_00ba_evBoxOk 6 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_83 :
    b6as_00ba_evBoxOk 6 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_84 :
    b6as_00ba_evBoxOk 6 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_85 :
    b6as_00ba_evBoxOk 6 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_86 :
    b6as_00ba_evBoxOk 6 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_87 :
    b6as_00ba_evBoxOk 6 ⟨287, 288, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_88 :
    b6as_00ba_evBoxOk 6 ⟨288, 289, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_89 :
    b6as_00ba_evBoxOk 6 ⟨289, 290, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_90 :
    b6as_00ba_evBoxOk 6 ⟨290, 291, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_91 :
    b6as_00ba_evBoxOk 6 ⟨291, 292, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_92 :
    b6as_00ba_evBoxOk 6 ⟨292, 293, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_93 :
    b6as_00ba_evBoxOk 6 ⟨293, 294, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_94 :
    b6as_00ba_evBoxOk 6 ⟨294, 295, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_95 :
    b6as_00ba_evBoxOk 6 ⟨295, 296, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_96 :
    b6as_00ba_evBoxOk 6 ⟨296, 297, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_97 :
    b6as_00ba_evBoxOk 6 ⟨297, 298, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_98 :
    b6as_00ba_evBoxOk 6 ⟨298, 299, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_99 :
    b6as_00ba_evBoxOk 6 ⟨299, 301, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_100 :
    b6as_00ba_evBoxOk 6 ⟨301, 303, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_101 :
    b6as_00ba_evBoxOk 6 ⟨303, 304, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_102 :
    b6as_00ba_evBoxOk 6 ⟨304, 305, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_103 :
    b6as_00ba_evBoxOk 6 ⟨305, 306, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_104 :
    b6as_00ba_evBoxOk 6 ⟨306, 307, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_105 :
    b6as_00ba_evBoxOk 6 ⟨307, 308, 32, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_106 :
    b6as_00ba_evBoxOk 6 ⟨308, 309, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_107 :
    b6as_00ba_evBoxOk 6 ⟨309, 310, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_108 :
    b6as_00ba_evBoxOk 6 ⟨310, 311, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_109 :
    b6as_00ba_evBoxOk 6 ⟨311, 312, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_110 :
    b6as_00ba_evBoxOk 6 ⟨312, 313, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_111 :
    b6as_00ba_evBoxOk 6 ⟨313, 314, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_112 :
    b6as_00ba_evBoxOk 6 ⟨314, 315, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_113 :
    b6as_00ba_evBoxOk 6 ⟨315, 316, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_114 :
    b6as_00ba_evBoxOk 6 ⟨316, 317, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_115 :
    b6as_00ba_evBoxOk 6 ⟨317, 318, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_116 :
    b6as_00ba_evBoxOk 6 ⟨318, 319, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_117 :
    b6as_00ba_evBoxOk 6 ⟨319, 320, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_118 :
    b6as_00ba_evBoxOk 6 ⟨320, 321, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_119 :
    b6as_00ba_evBoxOk 6 ⟨321, 322, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_120 :
    b6as_00ba_evBoxOk 6 ⟨322, 323, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_121 :
    b6as_00ba_evBoxOk 6 ⟨646, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_122 :
    b6as_00ba_evBoxOk 6 ⟨647, 648, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_123 :
    b6as_00ba_evBoxOk 6 ⟨648, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_124 :
    b6as_00ba_evBoxOk 6 ⟨649, 650, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_125 :
    b6as_00ba_evBoxOk 6 ⟨650, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_126 :
    b6as_00ba_evBoxOk 6 ⟨651, 652, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_127 :
    b6as_00ba_evBoxOk 6 ⟨652, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_128 :
    b6as_00ba_evBoxOk 6 ⟨653, 654, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_129 :
    b6as_00ba_evBoxOk 6 ⟨654, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_130 :
    b6as_00ba_evBoxOk 6 ⟨655, 656, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_131 :
    b6as_00ba_evBoxOk 6 ⟨656, 657, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_132 :
    b6as_00ba_evBoxOk 6 ⟨657, 658, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_133 :
    b6as_00ba_evBoxOk 6 ⟨658, 659, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_134 :
    b6as_00ba_evBoxOk 6 ⟨659, 660, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_135 :
    b6as_00ba_evBoxOk 6 ⟨660, 661, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_136 :
    b6as_00ba_evBoxOk 6 ⟨661, 662, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_137 :
    b6as_00ba_evBoxOk 6 ⟨662, 663, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_138 :
    b6as_00ba_evBoxOk 6 ⟨663, 664, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_139 :
    b6as_00ba_evBoxOk 6 ⟨664, 665, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_140 :
    b6as_00ba_evBoxOk 6 ⟨665, 666, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_141 :
    b6as_00ba_evBoxOk 6 ⟨666, 667, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_142 :
    b6as_00ba_evBoxOk 6 ⟨667, 668, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_143 :
    b6as_00ba_evBoxOk 6 ⟨668, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_144 :
    b6as_00ba_evBoxOk 6 ⟨669, 670, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_145 :
    b6as_00ba_evBoxOk 6 ⟨670, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_146 :
    b6as_00ba_evBoxOk 6 ⟨671, 672, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_147 :
    b6as_00ba_evBoxOk 6 ⟨672, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_148 :
    b6as_00ba_evBoxOk 6 ⟨673, 674, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_149 :
    b6as_00ba_evBoxOk 6 ⟨674, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_150 :
    b6as_00ba_evBoxOk 6 ⟨675, 676, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_151 :
    b6as_00ba_evBoxOk 6 ⟨676, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_152 :
    b6as_00ba_evBoxOk 6 ⟨677, 678, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_153 :
    b6as_00ba_evBoxOk 6 ⟨339, 340, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_154 :
    b6as_00ba_evBoxOk 6 ⟨340, 341, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_155 :
    b6as_00ba_evBoxOk 6 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_156 :
    b6as_00ba_evBoxOk 6 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_157 :
    b6as_00ba_evBoxOk 6 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_158 :
    b6as_00ba_evBoxOk 6 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_159 :
    b6as_00ba_evBoxOk 6 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_160 :
    b6as_00ba_evBoxOk 6 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_161 :
    b6as_00ba_evBoxOk 6 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_162 :
    b6as_00ba_evBoxOk 6 ⟨348, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_163 :
    b6as_00ba_evBoxOk 6 ⟨349, 350, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_164 :
    b6as_00ba_evBoxOk 6 ⟨350, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_165 :
    b6as_00ba_evBoxOk 6 ⟨351, 352, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_166 :
    b6as_00ba_evBoxOk 6 ⟨352, 353, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_167 :
    b6as_00ba_evBoxOk 6 ⟨353, 354, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_168 :
    b6as_00ba_evBoxOk 6 ⟨354, 355, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_169 :
    b6as_00ba_evBoxOk 6 ⟨355, 356, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_170 :
    b6as_00ba_evBoxOk 6 ⟨356, 357, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_171 :
    b6as_00ba_evBoxOk 6 ⟨357, 359, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_172 :
    b6as_00ba_evBoxOk 6 ⟨359, 361, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_173 :
    b6as_00ba_evBoxOk 6 ⟨361, 363, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_174 :
    b6as_00ba_evBoxOk 6 ⟨363, 365, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_175 :
    b6as_00ba_evBoxOk 6 ⟨365, 367, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_176 :
    b6as_00ba_evBoxOk 6 ⟨367, 369, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_177 :
    b6as_00ba_evBoxOk 6 ⟨369, 371, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_178 :
    b6as_00ba_evBoxOk 6 ⟨371, 373, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_179 :
    b6as_00ba_evBoxOk 6 ⟨373, 375, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_180 :
    b6as_00ba_evBoxOk 6 ⟨375, 377, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_181 :
    b6as_00ba_evBoxOk 6 ⟨377, 379, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_182 :
    b6as_00ba_evBoxOk 6 ⟨379, 381, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_183 :
    b6as_00ba_evBoxOk 6 ⟨381, 383, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_184 :
    b6as_00ba_evBoxOk 6 ⟨383, 385, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_185 :
    b6as_00ba_evBoxOk 6 ⟨385, 387, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_186 :
    b6as_00ba_evBoxOk 6 ⟨387, 389, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_187 :
    b6as_00ba_evBoxOk 6 ⟨389, 391, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_188 :
    b6as_00ba_evBoxOk 6 ⟨391, 393, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_189 :
    b6as_00ba_evBoxOk 6 ⟨393, 395, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_190 :
    b6as_00ba_evBoxOk 6 ⟨395, 397, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_191 :
    b6as_00ba_evBoxOk 6 ⟨397, 399, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_192 :
    b6as_00ba_evBoxOk 6 ⟨399, 401, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_193 :
    b6as_00ba_evBoxOk 6 ⟨401, 403, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_194 :
    b6as_00ba_evBoxOk 6 ⟨403, 407, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_195 :
    b6as_00ba_evBoxOk 6 ⟨407, 411, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_196 :
    b6as_00ba_evBoxOk 6 ⟨411, 415, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_197 :
    b6as_00ba_evBoxOk 6 ⟨415, 419, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_198 :
    b6as_00ba_evBoxOk 6 ⟨419, 423, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_199 :
    b6as_00ba_evBoxOk 6 ⟨423, 427, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_200 :
    b6as_00ba_evBoxOk 6 ⟨427, 431, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_201 :
    b6as_00ba_evBoxOk 6 ⟨431, 435, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_202 :
    b6as_00ba_evBoxOk 6 ⟨435, 439, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_203 :
    b6as_00ba_evBoxOk 6 ⟨439, 443, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_204 :
    b6as_00ba_evBoxOk 6 ⟨443, 447, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_205 :
    b6as_00ba_evBoxOk 6 ⟨447, 451, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_206 :
    b6as_00ba_evBoxOk 6 ⟨451, 455, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_207 :
    b6as_00ba_evBoxOk 6 ⟨455, 459, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_208 :
    b6as_00ba_evBoxOk 6 ⟨459, 463, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_209 :
    b6as_00ba_evBoxOk 6 ⟨463, 467, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_210 :
    b6as_00ba_evBoxOk 6 ⟨467, 471, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_211 :
    b6as_00ba_evBoxOk 6 ⟨471, 475, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_212 :
    b6as_00ba_evBoxOk 6 ⟨475, 479, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_213 :
    b6as_00ba_evBoxOk 6 ⟨479, 483, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_214 :
    b6as_00ba_evBoxOk 6 ⟨483, 487, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_215 :
    b6as_00ba_evBoxOk 6 ⟨487, 491, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_216 :
    b6as_00ba_evBoxOk 6 ⟨491, 495, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_217 :
    b6as_00ba_evBoxOk 6 ⟨495, 503, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_218 :
    b6as_00ba_evBoxOk 6 ⟨503, 511, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_219 :
    b6as_00ba_evBoxOk 6 ⟨511, 519, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_220 :
    b6as_00ba_evBoxOk 6 ⟨519, 527, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_221 :
    b6as_00ba_evBoxOk 6 ⟨527, 535, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_222 :
    b6as_00ba_evBoxOk 6 ⟨535, 543, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_223 :
    b6as_00ba_evBoxOk 6 ⟨543, 551, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_224 :
    b6as_00ba_evBoxOk 6 ⟨551, 559, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_225 :
    b6as_00ba_evBoxOk 6 ⟨559, 567, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_226 :
    b6as_00ba_evBoxOk 6 ⟨567, 575, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_227 :
    b6as_00ba_evBoxOk 6 ⟨575, 583, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_228 :
    b6as_00ba_evBoxOk 6 ⟨583, 591, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_229 :
    b6as_00ba_evBoxOk 6 ⟨591, 599, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_230 :
    b6as_00ba_evBoxOk 6 ⟨599, 607, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_231 :
    b6as_00ba_evBoxOk 6 ⟨607, 615, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_232 :
    b6as_00ba_evBoxOk 6 ⟨615, 623, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_233 :
    b6as_00ba_evBoxOk 6 ⟨623, 631, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_234 :
    b6as_00ba_evBoxOk 6 ⟨631, 639, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_235 :
    b6as_00ba_evBoxOk 6 ⟨639, 655, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_236 :
    b6as_00ba_evBoxOk 6 ⟨655, 671, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_237 :
    b6as_00ba_evBoxOk 6 ⟨671, 687, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_238 :
    b6as_00ba_evBoxOk 6 ⟨687, 703, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_239 :
    b6as_00ba_evBoxOk 6 ⟨703, 719, 32, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_240 :
    b6as_00ba_evBoxOk 6 ⟨719, 735, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_241 :
    b6as_00ba_evBoxOk 6 ⟨735, 751, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_242 :
    b6as_00ba_evBoxOk 6 ⟨751, 767, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_243 :
    b6as_00ba_evBoxOk 6 ⟨767, 783, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_244 :
    b6as_00ba_evBoxOk 6 ⟨783, 799, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_245 :
    b6as_00ba_evBoxOk 6 ⟨799, 815, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_246 :
    b6as_00ba_evBoxOk 6 ⟨815, 831, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_247 :
    b6as_00ba_evBoxOk 6 ⟨831, 847, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_248 :
    b6as_00ba_evBoxOk 6 ⟨847, 863, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_249 :
    b6as_00ba_evBoxOk 6 ⟨863, 879, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_250 :
    b6as_00ba_evBoxOk 6 ⟨879, 895, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_251 :
    b6as_00ba_evBoxOk 6 ⟨895, 911, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_252 :
    b6as_00ba_evBoxOk 6 ⟨911, 927, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_253 :
    b6as_00ba_evBoxOk 6 ⟨927, 959, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_254 :
    b6as_00ba_evBoxOk 6 ⟨959, 991, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_255 :
    b6as_00ba_evBoxOk 6 ⟨991, 1023, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_256 :
    b6as_00ba_evBoxOk 6 ⟨1023, 1055, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_257 :
    b6as_00ba_evBoxOk 6 ⟨1055, 1087, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_258 :
    b6as_00ba_evBoxOk 6 ⟨1087, 1119, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_259 :
    b6as_00ba_evBoxOk 6 ⟨1119, 1151, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_260 :
    b6as_00ba_evBoxOk 6 ⟨1151, 1183, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_261 :
    b6as_00ba_evBoxOk 6 ⟨1183, 1215, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_262 :
    b6as_00ba_evBoxOk 6 ⟨1215, 1247, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_263 :
    b6as_00ba_evBoxOk 6 ⟨1247, 1279, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_264 :
    b6as_00ba_evBoxOk 6 ⟨1279, 1311, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_265 :
    b6as_00ba_evBoxOk 6 ⟨1311, 1343, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_266 :
    b6as_00ba_evBoxOk 6 ⟨1343, 1375, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_267 :
    b6as_00ba_evBoxOk 6 ⟨1375, 1407, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_268 :
    b6as_00ba_evBoxOk 6 ⟨1407, 1439, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_269 :
    b6as_00ba_evBoxOk 6 ⟨1439, 1471, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_270 :
    b6as_00ba_evBoxOk 6 ⟨1471, 1503, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_271 :
    b6as_00ba_evBoxOk 6 ⟨1503, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6as_00ba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      6 48 1
      534 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      6 48 1
      7 1 (b6as_00ba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_59 <|
  hr
private theorem b6as_00ba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      6 48 1
      322 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      6 48 1
      534 64 (b6as_00ba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_119 <|
  hr
private theorem b6as_00ba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      6 48 1
      375 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      6 48 1
      322 32 (b6as_00ba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_179 <|
  hr
private theorem b6as_00ba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      6 48 1
      719 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      6 48 1
      375 32 (b6as_00ba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_239 <|
  hr
private theorem b6as_00ba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      6 48 1
      719 32 b6as_00ba_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6as_00ba_ev6_271 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6as_00ba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00ba_m11 b6as_00ba_m12 b6as_00ba_m22
      b6as_00ba_m11Col b6as_00ba_m12Col b6as_00ba_m22Col
      b6as_00ba_hsI b6as_00ba_hσI b6as_00ba_heI
      6 48 1
      7 1 b6as_00ba_ev6_boxes = true :=
  b6as_00ba_ev6_ok_s0 <|
  b6as_00ba_ev6_ok_s1 <|
  b6as_00ba_ev6_ok_s2 <|
  b6as_00ba_ev6_ok_s3 <|
  b6as_00ba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
