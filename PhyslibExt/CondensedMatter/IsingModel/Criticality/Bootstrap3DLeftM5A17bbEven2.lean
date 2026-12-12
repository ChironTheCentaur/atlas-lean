/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A17bbCore

/-!
# Mixed Even Chunk 2 for `[0.5105,0.512]x[1.2375,1.24]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m5a_17bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_17bb_ev4_0 :
    m5a_17bb_evBoxOk 4 ⟨320, 321, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_1 :
    m5a_17bb_evBoxOk 4 ⟨321, 323, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_2 :
    m5a_17bb_evBoxOk 4 ⟨323, 327, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_3 :
    m5a_17bb_evBoxOk 4 ⟨327, 331, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_4 :
    m5a_17bb_evBoxOk 4 ⟨331, 335, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_5 :
    m5a_17bb_evBoxOk 4 ⟨335, 339, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_6 :
    m5a_17bb_evBoxOk 4 ⟨339, 343, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_7 :
    m5a_17bb_evBoxOk 4 ⟨343, 347, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_8 :
    m5a_17bb_evBoxOk 4 ⟨347, 351, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_9 :
    m5a_17bb_evBoxOk 4 ⟨351, 355, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_10 :
    m5a_17bb_evBoxOk 4 ⟨355, 359, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_11 :
    m5a_17bb_evBoxOk 4 ⟨359, 363, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_12 :
    m5a_17bb_evBoxOk 4 ⟨363, 367, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_13 :
    m5a_17bb_evBoxOk 4 ⟨367, 371, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_14 :
    m5a_17bb_evBoxOk 4 ⟨371, 375, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_15 :
    m5a_17bb_evBoxOk 4 ⟨375, 379, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_16 :
    m5a_17bb_evBoxOk 4 ⟨379, 383, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_17 :
    m5a_17bb_evBoxOk 4 ⟨383, 387, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_18 :
    m5a_17bb_evBoxOk 4 ⟨387, 391, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_19 :
    m5a_17bb_evBoxOk 4 ⟨391, 395, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_20 :
    m5a_17bb_evBoxOk 4 ⟨395, 399, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_21 :
    m5a_17bb_evBoxOk 4 ⟨399, 403, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_22 :
    m5a_17bb_evBoxOk 4 ⟨403, 407, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_23 :
    m5a_17bb_evBoxOk 4 ⟨407, 411, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_24 :
    m5a_17bb_evBoxOk 4 ⟨411, 415, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_25 :
    m5a_17bb_evBoxOk 4 ⟨415, 419, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_26 :
    m5a_17bb_evBoxOk 4 ⟨419, 423, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_27 :
    m5a_17bb_evBoxOk 4 ⟨423, 427, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_28 :
    m5a_17bb_evBoxOk 4 ⟨427, 431, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_29 :
    m5a_17bb_evBoxOk 4 ⟨431, 435, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_30 :
    m5a_17bb_evBoxOk 4 ⟨435, 439, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_31 :
    m5a_17bb_evBoxOk 4 ⟨439, 441, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_32 :
    m5a_17bb_evBoxOk 4 ⟨441, 443, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_33 :
    m5a_17bb_evBoxOk 4 ⟨443, 445, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_34 :
    m5a_17bb_evBoxOk 4 ⟨445, 447, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_35 :
    m5a_17bb_evBoxOk 4 ⟨447, 449, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_36 :
    m5a_17bb_evBoxOk 4 ⟨449, 451, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_37 :
    m5a_17bb_evBoxOk 4 ⟨451, 453, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_38 :
    m5a_17bb_evBoxOk 4 ⟨453, 455, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_39 :
    m5a_17bb_evBoxOk 4 ⟨455, 457, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_40 :
    m5a_17bb_evBoxOk 4 ⟨457, 459, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_41 :
    m5a_17bb_evBoxOk 4 ⟨459, 461, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_42 :
    m5a_17bb_evBoxOk 4 ⟨461, 463, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_43 :
    m5a_17bb_evBoxOk 4 ⟨463, 465, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_44 :
    m5a_17bb_evBoxOk 4 ⟨465, 467, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_45 :
    m5a_17bb_evBoxOk 4 ⟨467, 469, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_46 :
    m5a_17bb_evBoxOk 4 ⟨469, 471, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_47 :
    m5a_17bb_evBoxOk 4 ⟨471, 473, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_48 :
    m5a_17bb_evBoxOk 4 ⟨473, 475, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_49 :
    m5a_17bb_evBoxOk 4 ⟨475, 477, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_50 :
    m5a_17bb_evBoxOk 4 ⟨477, 479, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_51 :
    m5a_17bb_evBoxOk 4 ⟨479, 480, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_52 :
    m5a_17bb_evBoxOk 4 ⟨480, 481, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_53 :
    m5a_17bb_evBoxOk 4 ⟨481, 482, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_54 :
    m5a_17bb_evBoxOk 4 ⟨482, 483, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_55 :
    m5a_17bb_evBoxOk 4 ⟨483, 484, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_56 :
    m5a_17bb_evBoxOk 4 ⟨484, 485, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_57 :
    m5a_17bb_evBoxOk 4 ⟨485, 486, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_58 :
    m5a_17bb_evBoxOk 4 ⟨486, 487, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_59 :
    m5a_17bb_evBoxOk 4 ⟨487, 488, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_60 :
    m5a_17bb_evBoxOk 4 ⟨488, 489, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_61 :
    m5a_17bb_evBoxOk 4 ⟨489, 490, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_62 :
    m5a_17bb_evBoxOk 4 ⟨490, 491, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_63 :
    m5a_17bb_evBoxOk 4 ⟨491, 492, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_64 :
    m5a_17bb_evBoxOk 4 ⟨492, 493, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_65 :
    m5a_17bb_evBoxOk 4 ⟨493, 494, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_66 :
    m5a_17bb_evBoxOk 4 ⟨247, 248, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_67 :
    m5a_17bb_evBoxOk 4 ⟨248, 249, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_68 :
    m5a_17bb_evBoxOk 4 ⟨249, 250, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_69 :
    m5a_17bb_evBoxOk 4 ⟨250, 251, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_70 :
    m5a_17bb_evBoxOk 4 ⟨251, 252, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_71 :
    m5a_17bb_evBoxOk 4 ⟨252, 253, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_72 :
    m5a_17bb_evBoxOk 4 ⟨253, 254, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_73 :
    m5a_17bb_evBoxOk 4 ⟨254, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_74 :
    m5a_17bb_evBoxOk 4 ⟨255, 256, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_75 :
    m5a_17bb_evBoxOk 4 ⟨256, 257, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_76 :
    m5a_17bb_evBoxOk 4 ⟨257, 258, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_77 :
    m5a_17bb_evBoxOk 4 ⟨129, 130, 16, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_78 :
    m5a_17bb_evBoxOk 4 ⟨130, 131, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_79 :
    m5a_17bb_evBoxOk 4 ⟨131, 132, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_80 :
    m5a_17bb_evBoxOk 4 ⟨132, 133, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_81 :
    m5a_17bb_evBoxOk 4 ⟨133, 134, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_82 :
    m5a_17bb_evBoxOk 4 ⟨134, 135, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_83 :
    m5a_17bb_evBoxOk 4 ⟨135, 136, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_84 :
    m5a_17bb_evBoxOk 4 ⟨136, 137, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_85 :
    m5a_17bb_evBoxOk 4 ⟨137, 138, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_86 :
    m5a_17bb_evBoxOk 4 ⟨138, 139, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_87 :
    m5a_17bb_evBoxOk 4 ⟨139, 140, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_88 :
    m5a_17bb_evBoxOk 4 ⟨140, 141, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_89 :
    m5a_17bb_evBoxOk 4 ⟨141, 143, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_90 :
    m5a_17bb_evBoxOk 4 ⟨143, 145, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_91 :
    m5a_17bb_evBoxOk 4 ⟨145, 147, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_92 :
    m5a_17bb_evBoxOk 4 ⟨147, 149, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_93 :
    m5a_17bb_evBoxOk 4 ⟨149, 151, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_94 :
    m5a_17bb_evBoxOk 4 ⟨151, 153, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_95 :
    m5a_17bb_evBoxOk 4 ⟨153, 155, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_96 :
    m5a_17bb_evBoxOk 4 ⟨155, 157, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_97 :
    m5a_17bb_evBoxOk 4 ⟨157, 159, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_98 :
    m5a_17bb_evBoxOk 4 ⟨159, 161, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_99 :
    m5a_17bb_evBoxOk 4 ⟨161, 163, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_100 :
    m5a_17bb_evBoxOk 4 ⟨163, 165, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_101 :
    m5a_17bb_evBoxOk 4 ⟨165, 169, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_102 :
    m5a_17bb_evBoxOk 4 ⟨169, 173, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_103 :
    m5a_17bb_evBoxOk 4 ⟨173, 177, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_104 :
    m5a_17bb_evBoxOk 4 ⟨177, 181, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_105 :
    m5a_17bb_evBoxOk 4 ⟨181, 185, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_106 :
    m5a_17bb_evBoxOk 4 ⟨185, 189, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_107 :
    m5a_17bb_evBoxOk 4 ⟨189, 193, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_108 :
    m5a_17bb_evBoxOk 4 ⟨193, 197, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_109 :
    m5a_17bb_evBoxOk 4 ⟨197, 201, 16, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_110 :
    m5a_17bb_evBoxOk 4 ⟨201, 205, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_111 :
    m5a_17bb_evBoxOk 4 ⟨205, 209, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_112 :
    m5a_17bb_evBoxOk 4 ⟨209, 213, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_113 :
    m5a_17bb_evBoxOk 4 ⟨213, 217, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_114 :
    m5a_17bb_evBoxOk 4 ⟨217, 221, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_115 :
    m5a_17bb_evBoxOk 4 ⟨221, 229, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_116 :
    m5a_17bb_evBoxOk 4 ⟨229, 237, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_117 :
    m5a_17bb_evBoxOk 4 ⟨237, 245, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_118 :
    m5a_17bb_evBoxOk 4 ⟨245, 253, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_119 :
    m5a_17bb_evBoxOk 4 ⟨253, 261, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_120 :
    m5a_17bb_evBoxOk 4 ⟨261, 269, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_121 :
    m5a_17bb_evBoxOk 4 ⟨269, 277, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_122 :
    m5a_17bb_evBoxOk 4 ⟨277, 285, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_123 :
    m5a_17bb_evBoxOk 4 ⟨285, 293, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_124 :
    m5a_17bb_evBoxOk 4 ⟨293, 301, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_125 :
    m5a_17bb_evBoxOk 4 ⟨301, 309, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_126 :
    m5a_17bb_evBoxOk 4 ⟨309, 317, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_127 :
    m5a_17bb_evBoxOk 4 ⟨317, 325, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_128 :
    m5a_17bb_evBoxOk 4 ⟨325, 333, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_129 :
    m5a_17bb_evBoxOk 4 ⟨333, 341, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_130 :
    m5a_17bb_evBoxOk 4 ⟨341, 357, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_131 :
    m5a_17bb_evBoxOk 4 ⟨357, 373, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_132 :
    m5a_17bb_evBoxOk 4 ⟨373, 389, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_133 :
    m5a_17bb_evBoxOk 4 ⟨389, 405, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_134 :
    m5a_17bb_evBoxOk 4 ⟨405, 421, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_135 :
    m5a_17bb_evBoxOk 4 ⟨421, 437, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_136 :
    m5a_17bb_evBoxOk 4 ⟨437, 453, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_137 :
    m5a_17bb_evBoxOk 4 ⟨453, 469, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_138 :
    m5a_17bb_evBoxOk 4 ⟨469, 485, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_139 :
    m5a_17bb_evBoxOk 4 ⟨485, 501, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_140 :
    m5a_17bb_evBoxOk 4 ⟨501, 517, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_141 :
    m5a_17bb_evBoxOk 4 ⟨517, 533, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_142 :
    m5a_17bb_evBoxOk 4 ⟨533, 549, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_143 :
    m5a_17bb_evBoxOk 4 ⟨549, 565, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_144 :
    m5a_17bb_evBoxOk 4 ⟨565, 581, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_145 :
    m5a_17bb_evBoxOk 4 ⟨581, 597, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_146 :
    m5a_17bb_evBoxOk 4 ⟨597, 629, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_147 :
    m5a_17bb_evBoxOk 4 ⟨629, 640, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_17bb_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17bb_m11 m5a_17bb_m12 m5a_17bb_m22
      m5a_17bb_m11Col m5a_17bb_m12Col m5a_17bb_m22Col
      m5a_17bb_hsI m5a_17bb_hσI m5a_17bb_heI
      4 40 1
      488 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17bb_m11 m5a_17bb_m12 m5a_17bb_m22
      m5a_17bb_m11Col m5a_17bb_m12Col m5a_17bb_m22Col
      m5a_17bb_hsI m5a_17bb_hσI m5a_17bb_heI
      4 40 1
      5 1 (m5a_17bb_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_59 <|
  hr
private theorem m5a_17bb_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17bb_m11 m5a_17bb_m12 m5a_17bb_m22
      m5a_17bb_m11Col m5a_17bb_m12Col m5a_17bb_m22Col
      m5a_17bb_hsI m5a_17bb_hσI m5a_17bb_heI
      4 40 1
      261 16 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17bb_m11 m5a_17bb_m12 m5a_17bb_m22
      m5a_17bb_m11Col m5a_17bb_m12Col m5a_17bb_m22Col
      m5a_17bb_hsI m5a_17bb_hσI m5a_17bb_heI
      4 40 1
      488 64 (m5a_17bb_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_119 <|
  hr
private theorem m5a_17bb_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17bb_m11 m5a_17bb_m12 m5a_17bb_m22
      m5a_17bb_m11Col m5a_17bb_m12Col m5a_17bb_m22Col
      m5a_17bb_hsI m5a_17bb_hσI m5a_17bb_heI
      4 40 1
      261 16 m5a_17bb_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17bb_ev4_147 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5a_17bb_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17bb_m11 m5a_17bb_m12 m5a_17bb_m22
      m5a_17bb_m11Col m5a_17bb_m12Col m5a_17bb_m22Col
      m5a_17bb_hsI m5a_17bb_hσI m5a_17bb_heI
      4 40 1
      5 1 m5a_17bb_ev4_boxes = true :=
  m5a_17bb_ev4_ok_s0 <|
  m5a_17bb_ev4_ok_s1 <|
  m5a_17bb_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
