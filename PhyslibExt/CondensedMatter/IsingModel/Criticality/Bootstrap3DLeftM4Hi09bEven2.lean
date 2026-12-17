/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi09bCore

/-!
# Mixed Even Chunk 2 for `[0.508,0.5085]x[1.26625,1.27]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m4hi_09b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_09b_ev4_0 :
    m4hi_09b_evBoxOk 4 ⟨320, 321, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_1 :
    m4hi_09b_evBoxOk 4 ⟨321, 323, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_2 :
    m4hi_09b_evBoxOk 4 ⟨323, 327, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_3 :
    m4hi_09b_evBoxOk 4 ⟨327, 331, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_4 :
    m4hi_09b_evBoxOk 4 ⟨331, 335, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_5 :
    m4hi_09b_evBoxOk 4 ⟨335, 339, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_6 :
    m4hi_09b_evBoxOk 4 ⟨339, 343, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_7 :
    m4hi_09b_evBoxOk 4 ⟨343, 347, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_8 :
    m4hi_09b_evBoxOk 4 ⟨347, 351, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_9 :
    m4hi_09b_evBoxOk 4 ⟨351, 355, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_10 :
    m4hi_09b_evBoxOk 4 ⟨355, 359, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_11 :
    m4hi_09b_evBoxOk 4 ⟨359, 363, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_12 :
    m4hi_09b_evBoxOk 4 ⟨363, 367, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_13 :
    m4hi_09b_evBoxOk 4 ⟨367, 371, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_14 :
    m4hi_09b_evBoxOk 4 ⟨371, 375, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_15 :
    m4hi_09b_evBoxOk 4 ⟨375, 379, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_16 :
    m4hi_09b_evBoxOk 4 ⟨379, 383, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_17 :
    m4hi_09b_evBoxOk 4 ⟨383, 387, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_18 :
    m4hi_09b_evBoxOk 4 ⟨387, 391, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_19 :
    m4hi_09b_evBoxOk 4 ⟨391, 395, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_20 :
    m4hi_09b_evBoxOk 4 ⟨395, 399, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_21 :
    m4hi_09b_evBoxOk 4 ⟨399, 403, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_22 :
    m4hi_09b_evBoxOk 4 ⟨403, 407, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_23 :
    m4hi_09b_evBoxOk 4 ⟨407, 411, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_24 :
    m4hi_09b_evBoxOk 4 ⟨411, 415, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_25 :
    m4hi_09b_evBoxOk 4 ⟨415, 419, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_26 :
    m4hi_09b_evBoxOk 4 ⟨419, 423, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_27 :
    m4hi_09b_evBoxOk 4 ⟨423, 427, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_28 :
    m4hi_09b_evBoxOk 4 ⟨427, 431, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_29 :
    m4hi_09b_evBoxOk 4 ⟨431, 435, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_30 :
    m4hi_09b_evBoxOk 4 ⟨435, 439, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_31 :
    m4hi_09b_evBoxOk 4 ⟨439, 443, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_32 :
    m4hi_09b_evBoxOk 4 ⟨443, 447, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_33 :
    m4hi_09b_evBoxOk 4 ⟨447, 451, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_34 :
    m4hi_09b_evBoxOk 4 ⟨451, 455, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_35 :
    m4hi_09b_evBoxOk 4 ⟨455, 459, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_36 :
    m4hi_09b_evBoxOk 4 ⟨459, 461, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_37 :
    m4hi_09b_evBoxOk 4 ⟨461, 463, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_38 :
    m4hi_09b_evBoxOk 4 ⟨463, 465, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_39 :
    m4hi_09b_evBoxOk 4 ⟨465, 467, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_40 :
    m4hi_09b_evBoxOk 4 ⟨467, 469, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_41 :
    m4hi_09b_evBoxOk 4 ⟨469, 471, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_42 :
    m4hi_09b_evBoxOk 4 ⟨471, 473, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_43 :
    m4hi_09b_evBoxOk 4 ⟨473, 475, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_44 :
    m4hi_09b_evBoxOk 4 ⟨475, 477, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_45 :
    m4hi_09b_evBoxOk 4 ⟨477, 479, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_46 :
    m4hi_09b_evBoxOk 4 ⟨479, 481, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_47 :
    m4hi_09b_evBoxOk 4 ⟨481, 482, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_48 :
    m4hi_09b_evBoxOk 4 ⟨482, 483, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_49 :
    m4hi_09b_evBoxOk 4 ⟨483, 484, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_50 :
    m4hi_09b_evBoxOk 4 ⟨484, 485, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_51 :
    m4hi_09b_evBoxOk 4 ⟨485, 486, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_52 :
    m4hi_09b_evBoxOk 4 ⟨486, 487, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_53 :
    m4hi_09b_evBoxOk 4 ⟨487, 488, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_54 :
    m4hi_09b_evBoxOk 4 ⟨488, 489, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_55 :
    m4hi_09b_evBoxOk 4 ⟨489, 490, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_56 :
    m4hi_09b_evBoxOk 4 ⟨245, 246, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_57 :
    m4hi_09b_evBoxOk 4 ⟨246, 247, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_58 :
    m4hi_09b_evBoxOk 4 ⟨247, 248, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_59 :
    m4hi_09b_evBoxOk 4 ⟨248, 249, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_60 :
    m4hi_09b_evBoxOk 4 ⟨249, 250, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_61 :
    m4hi_09b_evBoxOk 4 ⟨250, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_62 :
    m4hi_09b_evBoxOk 4 ⟨251, 252, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_63 :
    m4hi_09b_evBoxOk 4 ⟨252, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_64 :
    m4hi_09b_evBoxOk 4 ⟨253, 254, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_65 :
    m4hi_09b_evBoxOk 4 ⟨127, 128, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_66 :
    m4hi_09b_evBoxOk 4 ⟨128, 129, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_67 :
    m4hi_09b_evBoxOk 4 ⟨129, 130, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_68 :
    m4hi_09b_evBoxOk 4 ⟨130, 131, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_69 :
    m4hi_09b_evBoxOk 4 ⟨131, 132, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_70 :
    m4hi_09b_evBoxOk 4 ⟨132, 133, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_71 :
    m4hi_09b_evBoxOk 4 ⟨133, 134, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_72 :
    m4hi_09b_evBoxOk 4 ⟨134, 135, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_73 :
    m4hi_09b_evBoxOk 4 ⟨135, 136, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_74 :
    m4hi_09b_evBoxOk 4 ⟨136, 137, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_75 :
    m4hi_09b_evBoxOk 4 ⟨137, 139, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_76 :
    m4hi_09b_evBoxOk 4 ⟨139, 141, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_77 :
    m4hi_09b_evBoxOk 4 ⟨141, 143, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_78 :
    m4hi_09b_evBoxOk 4 ⟨143, 145, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_79 :
    m4hi_09b_evBoxOk 4 ⟨145, 147, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_80 :
    m4hi_09b_evBoxOk 4 ⟨147, 149, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_81 :
    m4hi_09b_evBoxOk 4 ⟨149, 151, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_82 :
    m4hi_09b_evBoxOk 4 ⟨151, 153, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_83 :
    m4hi_09b_evBoxOk 4 ⟨153, 155, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_84 :
    m4hi_09b_evBoxOk 4 ⟨155, 157, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_85 :
    m4hi_09b_evBoxOk 4 ⟨157, 159, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_86 :
    m4hi_09b_evBoxOk 4 ⟨159, 161, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_87 :
    m4hi_09b_evBoxOk 4 ⟨161, 165, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_88 :
    m4hi_09b_evBoxOk 4 ⟨165, 169, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_89 :
    m4hi_09b_evBoxOk 4 ⟨169, 173, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_90 :
    m4hi_09b_evBoxOk 4 ⟨173, 177, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_91 :
    m4hi_09b_evBoxOk 4 ⟨177, 181, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_92 :
    m4hi_09b_evBoxOk 4 ⟨181, 185, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_93 :
    m4hi_09b_evBoxOk 4 ⟨185, 189, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_94 :
    m4hi_09b_evBoxOk 4 ⟨189, 193, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_95 :
    m4hi_09b_evBoxOk 4 ⟨193, 197, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_96 :
    m4hi_09b_evBoxOk 4 ⟨197, 201, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_97 :
    m4hi_09b_evBoxOk 4 ⟨201, 205, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_98 :
    m4hi_09b_evBoxOk 4 ⟨205, 209, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_99 :
    m4hi_09b_evBoxOk 4 ⟨209, 213, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_100 :
    m4hi_09b_evBoxOk 4 ⟨213, 221, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_101 :
    m4hi_09b_evBoxOk 4 ⟨221, 229, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_102 :
    m4hi_09b_evBoxOk 4 ⟨229, 237, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_103 :
    m4hi_09b_evBoxOk 4 ⟨237, 245, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_104 :
    m4hi_09b_evBoxOk 4 ⟨245, 253, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_105 :
    m4hi_09b_evBoxOk 4 ⟨253, 261, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_106 :
    m4hi_09b_evBoxOk 4 ⟨261, 269, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_107 :
    m4hi_09b_evBoxOk 4 ⟨269, 277, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_108 :
    m4hi_09b_evBoxOk 4 ⟨277, 285, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_109 :
    m4hi_09b_evBoxOk 4 ⟨285, 293, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_110 :
    m4hi_09b_evBoxOk 4 ⟨293, 301, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_111 :
    m4hi_09b_evBoxOk 4 ⟨301, 309, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_112 :
    m4hi_09b_evBoxOk 4 ⟨309, 317, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_113 :
    m4hi_09b_evBoxOk 4 ⟨317, 325, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_114 :
    m4hi_09b_evBoxOk 4 ⟨325, 333, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_115 :
    m4hi_09b_evBoxOk 4 ⟨333, 349, 16, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_116 :
    m4hi_09b_evBoxOk 4 ⟨349, 365, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_117 :
    m4hi_09b_evBoxOk 4 ⟨365, 381, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_118 :
    m4hi_09b_evBoxOk 4 ⟨381, 397, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_119 :
    m4hi_09b_evBoxOk 4 ⟨397, 413, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_120 :
    m4hi_09b_evBoxOk 4 ⟨413, 429, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_121 :
    m4hi_09b_evBoxOk 4 ⟨429, 445, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_122 :
    m4hi_09b_evBoxOk 4 ⟨445, 461, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_123 :
    m4hi_09b_evBoxOk 4 ⟨461, 477, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_124 :
    m4hi_09b_evBoxOk 4 ⟨477, 493, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_125 :
    m4hi_09b_evBoxOk 4 ⟨493, 509, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_126 :
    m4hi_09b_evBoxOk 4 ⟨509, 525, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_127 :
    m4hi_09b_evBoxOk 4 ⟨525, 541, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_128 :
    m4hi_09b_evBoxOk 4 ⟨541, 557, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_129 :
    m4hi_09b_evBoxOk 4 ⟨557, 573, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_130 :
    m4hi_09b_evBoxOk 4 ⟨573, 589, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_131 :
    m4hi_09b_evBoxOk 4 ⟨589, 605, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_132 :
    m4hi_09b_evBoxOk 4 ⟨605, 637, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_133 :
    m4hi_09b_evBoxOk 4 ⟨637, 640, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m4hi_09b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      4 40 1
      249 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      4 40 1
      5 1 (m4hi_09b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_59 <|
  hr
private theorem m4hi_09b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      4 40 1
      413 16 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      4 40 1
      249 32 (m4hi_09b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_119 <|
  hr
private theorem m4hi_09b_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      4 40 1
      413 16 m4hi_09b_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_09b_ev4_133 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4hi_09b_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_09b_m11 m4hi_09b_m12 m4hi_09b_m22
      m4hi_09b_m11Col m4hi_09b_m12Col m4hi_09b_m22Col
      m4hi_09b_hsI m4hi_09b_hσI m4hi_09b_heI
      4 40 1
      5 1 m4hi_09b_ev4_boxes = true :=
  m4hi_09b_ev4_ok_s0 <|
  m4hi_09b_ev4_ok_s1 <|
  m4hi_09b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
