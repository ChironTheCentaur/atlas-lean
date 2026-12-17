/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A15aCore

/-!
# Mixed Even Chunk 2 for `[0.5105,0.512]x[1.21,1.215]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m5a_15a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_15a_ev4_0 :
    m5a_15a_evBoxOk 4 ⟨160, 161, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_1 :
    m5a_15a_evBoxOk 4 ⟨161, 162, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_2 :
    m5a_15a_evBoxOk 4 ⟨162, 163, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_3 :
    m5a_15a_evBoxOk 4 ⟨163, 165, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_4 :
    m5a_15a_evBoxOk 4 ⟨165, 167, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_5 :
    m5a_15a_evBoxOk 4 ⟨167, 169, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_6 :
    m5a_15a_evBoxOk 4 ⟨169, 171, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_7 :
    m5a_15a_evBoxOk 4 ⟨171, 173, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_8 :
    m5a_15a_evBoxOk 4 ⟨173, 175, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_9 :
    m5a_15a_evBoxOk 4 ⟨175, 177, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_10 :
    m5a_15a_evBoxOk 4 ⟨177, 179, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_11 :
    m5a_15a_evBoxOk 4 ⟨179, 181, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_12 :
    m5a_15a_evBoxOk 4 ⟨181, 183, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_13 :
    m5a_15a_evBoxOk 4 ⟨183, 185, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_14 :
    m5a_15a_evBoxOk 4 ⟨185, 187, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_15 :
    m5a_15a_evBoxOk 4 ⟨187, 189, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_16 :
    m5a_15a_evBoxOk 4 ⟨189, 191, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_17 :
    m5a_15a_evBoxOk 4 ⟨191, 193, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_18 :
    m5a_15a_evBoxOk 4 ⟨193, 195, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_19 :
    m5a_15a_evBoxOk 4 ⟨195, 197, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_20 :
    m5a_15a_evBoxOk 4 ⟨197, 199, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_21 :
    m5a_15a_evBoxOk 4 ⟨199, 201, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_22 :
    m5a_15a_evBoxOk 4 ⟨201, 203, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_23 :
    m5a_15a_evBoxOk 4 ⟨203, 205, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_24 :
    m5a_15a_evBoxOk 4 ⟨205, 207, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_25 :
    m5a_15a_evBoxOk 4 ⟨207, 209, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_26 :
    m5a_15a_evBoxOk 4 ⟨209, 211, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_27 :
    m5a_15a_evBoxOk 4 ⟨211, 213, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_28 :
    m5a_15a_evBoxOk 4 ⟨213, 215, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_29 :
    m5a_15a_evBoxOk 4 ⟨215, 217, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_30 :
    m5a_15a_evBoxOk 4 ⟨217, 219, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_31 :
    m5a_15a_evBoxOk 4 ⟨219, 221, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_32 :
    m5a_15a_evBoxOk 4 ⟨221, 223, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_33 :
    m5a_15a_evBoxOk 4 ⟨223, 224, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_34 :
    m5a_15a_evBoxOk 4 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_35 :
    m5a_15a_evBoxOk 4 ⟨225, 226, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_36 :
    m5a_15a_evBoxOk 4 ⟨226, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_37 :
    m5a_15a_evBoxOk 4 ⟨227, 228, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_38 :
    m5a_15a_evBoxOk 4 ⟨228, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_39 :
    m5a_15a_evBoxOk 4 ⟨229, 230, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_40 :
    m5a_15a_evBoxOk 4 ⟨230, 231, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_41 :
    m5a_15a_evBoxOk 4 ⟨231, 232, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_42 :
    m5a_15a_evBoxOk 4 ⟨232, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_43 :
    m5a_15a_evBoxOk 4 ⟨233, 234, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_44 :
    m5a_15a_evBoxOk 4 ⟨234, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_45 :
    m5a_15a_evBoxOk 4 ⟨235, 236, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_46 :
    m5a_15a_evBoxOk 4 ⟨236, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_47 :
    m5a_15a_evBoxOk 4 ⟨237, 238, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_48 :
    m5a_15a_evBoxOk 4 ⟨238, 239, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_49 :
    m5a_15a_evBoxOk 4 ⟨239, 240, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_50 :
    m5a_15a_evBoxOk 4 ⟨240, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_51 :
    m5a_15a_evBoxOk 4 ⟨241, 242, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_52 :
    m5a_15a_evBoxOk 4 ⟨242, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_53 :
    m5a_15a_evBoxOk 4 ⟨243, 245, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_54 :
    m5a_15a_evBoxOk 4 ⟨245, 247, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_55 :
    m5a_15a_evBoxOk 4 ⟨247, 249, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_56 :
    m5a_15a_evBoxOk 4 ⟨249, 251, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_57 :
    m5a_15a_evBoxOk 4 ⟨251, 253, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_58 :
    m5a_15a_evBoxOk 4 ⟨253, 255, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_59 :
    m5a_15a_evBoxOk 4 ⟨255, 257, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_60 :
    m5a_15a_evBoxOk 4 ⟨257, 259, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_61 :
    m5a_15a_evBoxOk 4 ⟨259, 261, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_62 :
    m5a_15a_evBoxOk 4 ⟨261, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_63 :
    m5a_15a_evBoxOk 4 ⟨263, 265, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_64 :
    m5a_15a_evBoxOk 4 ⟨265, 267, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_65 :
    m5a_15a_evBoxOk 4 ⟨267, 269, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_66 :
    m5a_15a_evBoxOk 4 ⟨269, 271, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_67 :
    m5a_15a_evBoxOk 4 ⟨271, 273, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_68 :
    m5a_15a_evBoxOk 4 ⟨273, 275, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_69 :
    m5a_15a_evBoxOk 4 ⟨275, 279, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_70 :
    m5a_15a_evBoxOk 4 ⟨279, 283, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_71 :
    m5a_15a_evBoxOk 4 ⟨283, 287, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_72 :
    m5a_15a_evBoxOk 4 ⟨287, 291, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_73 :
    m5a_15a_evBoxOk 4 ⟨291, 295, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_74 :
    m5a_15a_evBoxOk 4 ⟨295, 299, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_75 :
    m5a_15a_evBoxOk 4 ⟨299, 303, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_76 :
    m5a_15a_evBoxOk 4 ⟨303, 307, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_77 :
    m5a_15a_evBoxOk 4 ⟨307, 311, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_78 :
    m5a_15a_evBoxOk 4 ⟨311, 315, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_79 :
    m5a_15a_evBoxOk 4 ⟨315, 319, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_80 :
    m5a_15a_evBoxOk 4 ⟨319, 323, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_81 :
    m5a_15a_evBoxOk 4 ⟨323, 327, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_82 :
    m5a_15a_evBoxOk 4 ⟨327, 335, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_83 :
    m5a_15a_evBoxOk 4 ⟨335, 343, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_84 :
    m5a_15a_evBoxOk 4 ⟨343, 351, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_85 :
    m5a_15a_evBoxOk 4 ⟨351, 359, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_86 :
    m5a_15a_evBoxOk 4 ⟨359, 367, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_87 :
    m5a_15a_evBoxOk 4 ⟨367, 375, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_88 :
    m5a_15a_evBoxOk 4 ⟨375, 383, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_89 :
    m5a_15a_evBoxOk 4 ⟨383, 391, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_90 :
    m5a_15a_evBoxOk 4 ⟨391, 399, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_91 :
    m5a_15a_evBoxOk 4 ⟨399, 407, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_92 :
    m5a_15a_evBoxOk 4 ⟨407, 415, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_93 :
    m5a_15a_evBoxOk 4 ⟨415, 423, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_94 :
    m5a_15a_evBoxOk 4 ⟨423, 431, 32, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_95 :
    m5a_15a_evBoxOk 4 ⟨431, 439, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_96 :
    m5a_15a_evBoxOk 4 ⟨439, 455, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_97 :
    m5a_15a_evBoxOk 4 ⟨455, 471, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_98 :
    m5a_15a_evBoxOk 4 ⟨471, 487, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_99 :
    m5a_15a_evBoxOk 4 ⟨487, 503, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_100 :
    m5a_15a_evBoxOk 4 ⟨503, 519, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_101 :
    m5a_15a_evBoxOk 4 ⟨519, 535, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_102 :
    m5a_15a_evBoxOk 4 ⟨535, 551, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_103 :
    m5a_15a_evBoxOk 4 ⟨551, 567, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_104 :
    m5a_15a_evBoxOk 4 ⟨567, 583, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_105 :
    m5a_15a_evBoxOk 4 ⟨583, 599, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_106 :
    m5a_15a_evBoxOk 4 ⟨599, 615, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_107 :
    m5a_15a_evBoxOk 4 ⟨615, 631, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_108 :
    m5a_15a_evBoxOk 4 ⟨631, 647, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_109 :
    m5a_15a_evBoxOk 4 ⟨647, 663, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_110 :
    m5a_15a_evBoxOk 4 ⟨663, 679, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_111 :
    m5a_15a_evBoxOk 4 ⟨679, 711, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_112 :
    m5a_15a_evBoxOk 4 ⟨711, 743, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_113 :
    m5a_15a_evBoxOk 4 ⟨743, 775, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_114 :
    m5a_15a_evBoxOk 4 ⟨775, 807, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_115 :
    m5a_15a_evBoxOk 4 ⟨807, 839, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_116 :
    m5a_15a_evBoxOk 4 ⟨839, 871, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_117 :
    m5a_15a_evBoxOk 4 ⟨871, 903, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_118 :
    m5a_15a_evBoxOk 4 ⟨903, 935, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_119 :
    m5a_15a_evBoxOk 4 ⟨935, 967, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_120 :
    m5a_15a_evBoxOk 4 ⟨967, 999, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_121 :
    m5a_15a_evBoxOk 4 ⟨999, 1031, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_122 :
    m5a_15a_evBoxOk 4 ⟨1031, 1063, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_123 :
    m5a_15a_evBoxOk 4 ⟨1063, 1095, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_124 :
    m5a_15a_evBoxOk 4 ⟨1095, 1127, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_125 :
    m5a_15a_evBoxOk 4 ⟨1127, 1159, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_126 :
    m5a_15a_evBoxOk 4 ⟨1159, 1191, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_127 :
    m5a_15a_evBoxOk 4 ⟨1191, 1255, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_128 :
    m5a_15a_evBoxOk 4 ⟨1255, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_15a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_15a_m11 m5a_15a_m12 m5a_15a_m22
      m5a_15a_m11Col m5a_15a_m12Col m5a_15a_m22Col
      m5a_15a_hsI m5a_15a_hσI m5a_15a_heI
      4 40 1
      257 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_15a_m11 m5a_15a_m12 m5a_15a_m22
      m5a_15a_m11Col m5a_15a_m12Col m5a_15a_m22Col
      m5a_15a_hsI m5a_15a_hσI m5a_15a_heI
      4 40 1
      5 1 (m5a_15a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_59 <|
  hr
private theorem m5a_15a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_15a_m11 m5a_15a_m12 m5a_15a_m22
      m5a_15a_m11Col m5a_15a_m12Col m5a_15a_m22Col
      m5a_15a_hsI m5a_15a_hσI m5a_15a_heI
      4 40 1
      967 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_15a_m11 m5a_15a_m12 m5a_15a_m22
      m5a_15a_m11Col m5a_15a_m12Col m5a_15a_m22Col
      m5a_15a_hsI m5a_15a_hσI m5a_15a_heI
      4 40 1
      257 32 (m5a_15a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_119 <|
  hr
private theorem m5a_15a_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_15a_m11 m5a_15a_m12 m5a_15a_m22
      m5a_15a_m11Col m5a_15a_m12Col m5a_15a_m22Col
      m5a_15a_hsI m5a_15a_hσI m5a_15a_heI
      4 40 1
      967 32 m5a_15a_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_15a_ev4_128 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5a_15a_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_15a_m11 m5a_15a_m12 m5a_15a_m22
      m5a_15a_m11Col m5a_15a_m12Col m5a_15a_m22Col
      m5a_15a_hsI m5a_15a_hσI m5a_15a_heI
      4 40 1
      5 1 m5a_15a_ev4_boxes = true :=
  m5a_15a_ev4_ok_s0 <|
  m5a_15a_ev4_ok_s1 <|
  m5a_15a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
