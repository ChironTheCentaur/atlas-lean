/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A31baCore

/-!
# Mixed Even Chunk 2 for `[0.516,0.517]x[1.2775,1.27875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m8a_31ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_31ba_ev4_0 :
    m8a_31ba_evBoxOk 4 ⟨320, 321, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_1 :
    m8a_31ba_evBoxOk 4 ⟨321, 323, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_2 :
    m8a_31ba_evBoxOk 4 ⟨323, 325, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_3 :
    m8a_31ba_evBoxOk 4 ⟨325, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_4 :
    m8a_31ba_evBoxOk 4 ⟨327, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_5 :
    m8a_31ba_evBoxOk 4 ⟨329, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_6 :
    m8a_31ba_evBoxOk 4 ⟨331, 333, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_7 :
    m8a_31ba_evBoxOk 4 ⟨333, 334, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_8 :
    m8a_31ba_evBoxOk 4 ⟨334, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_9 :
    m8a_31ba_evBoxOk 4 ⟨335, 336, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_10 :
    m8a_31ba_evBoxOk 4 ⟨336, 337, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_11 :
    m8a_31ba_evBoxOk 4 ⟨337, 338, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_12 :
    m8a_31ba_evBoxOk 4 ⟨338, 339, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_13 :
    m8a_31ba_evBoxOk 4 ⟨339, 340, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_14 :
    m8a_31ba_evBoxOk 4 ⟨340, 341, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_15 :
    m8a_31ba_evBoxOk 4 ⟨682, 683, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_16 :
    m8a_31ba_evBoxOk 4 ⟨683, 684, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_17 :
    m8a_31ba_evBoxOk 4 ⟨684, 685, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_18 :
    m8a_31ba_evBoxOk 4 ⟨685, 686, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_19 :
    m8a_31ba_evBoxOk 4 ⟨686, 687, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_20 :
    m8a_31ba_evBoxOk 4 ⟨687, 688, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_21 :
    m8a_31ba_evBoxOk 4 ⟨688, 689, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_22 :
    m8a_31ba_evBoxOk 4 ⟨689, 690, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_23 :
    m8a_31ba_evBoxOk 4 ⟨690, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_24 :
    m8a_31ba_evBoxOk 4 ⟨691, 692, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_25 :
    m8a_31ba_evBoxOk 4 ⟨692, 693, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_26 :
    m8a_31ba_evBoxOk 4 ⟨693, 694, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_27 :
    m8a_31ba_evBoxOk 4 ⟨347, 348, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_28 :
    m8a_31ba_evBoxOk 4 ⟨348, 349, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_29 :
    m8a_31ba_evBoxOk 4 ⟨349, 350, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_30 :
    m8a_31ba_evBoxOk 4 ⟨350, 351, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_31 :
    m8a_31ba_evBoxOk 4 ⟨351, 352, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_32 :
    m8a_31ba_evBoxOk 4 ⟨352, 353, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_33 :
    m8a_31ba_evBoxOk 4 ⟨353, 354, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_34 :
    m8a_31ba_evBoxOk 4 ⟨354, 355, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_35 :
    m8a_31ba_evBoxOk 4 ⟨355, 356, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_36 :
    m8a_31ba_evBoxOk 4 ⟨356, 357, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_37 :
    m8a_31ba_evBoxOk 4 ⟨357, 358, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_38 :
    m8a_31ba_evBoxOk 4 ⟨358, 359, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_39 :
    m8a_31ba_evBoxOk 4 ⟨359, 360, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_40 :
    m8a_31ba_evBoxOk 4 ⟨360, 361, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_41 :
    m8a_31ba_evBoxOk 4 ⟨361, 362, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_42 :
    m8a_31ba_evBoxOk 4 ⟨181, 182, 32, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_43 :
    m8a_31ba_evBoxOk 4 ⟨182, 183, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_44 :
    m8a_31ba_evBoxOk 4 ⟨183, 184, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_45 :
    m8a_31ba_evBoxOk 4 ⟨184, 185, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_46 :
    m8a_31ba_evBoxOk 4 ⟨185, 186, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_47 :
    m8a_31ba_evBoxOk 4 ⟨186, 187, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_48 :
    m8a_31ba_evBoxOk 4 ⟨187, 188, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_49 :
    m8a_31ba_evBoxOk 4 ⟨188, 189, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_50 :
    m8a_31ba_evBoxOk 4 ⟨189, 190, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_51 :
    m8a_31ba_evBoxOk 4 ⟨190, 191, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_52 :
    m8a_31ba_evBoxOk 4 ⟨191, 192, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_53 :
    m8a_31ba_evBoxOk 4 ⟨192, 193, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_54 :
    m8a_31ba_evBoxOk 4 ⟨193, 194, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_55 :
    m8a_31ba_evBoxOk 4 ⟨194, 195, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_56 :
    m8a_31ba_evBoxOk 4 ⟨195, 196, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_57 :
    m8a_31ba_evBoxOk 4 ⟨196, 197, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_58 :
    m8a_31ba_evBoxOk 4 ⟨197, 198, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_59 :
    m8a_31ba_evBoxOk 4 ⟨198, 199, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_60 :
    m8a_31ba_evBoxOk 4 ⟨199, 200, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_61 :
    m8a_31ba_evBoxOk 4 ⟨200, 201, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_62 :
    m8a_31ba_evBoxOk 4 ⟨201, 202, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_63 :
    m8a_31ba_evBoxOk 4 ⟨202, 203, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_64 :
    m8a_31ba_evBoxOk 4 ⟨203, 204, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_65 :
    m8a_31ba_evBoxOk 4 ⟨204, 205, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_66 :
    m8a_31ba_evBoxOk 4 ⟨205, 206, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_67 :
    m8a_31ba_evBoxOk 4 ⟨206, 207, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_68 :
    m8a_31ba_evBoxOk 4 ⟨414, 415, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_69 :
    m8a_31ba_evBoxOk 4 ⟨415, 416, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_70 :
    m8a_31ba_evBoxOk 4 ⟨416, 417, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_71 :
    m8a_31ba_evBoxOk 4 ⟨417, 418, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_72 :
    m8a_31ba_evBoxOk 4 ⟨418, 419, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_73 :
    m8a_31ba_evBoxOk 4 ⟨419, 420, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_74 :
    m8a_31ba_evBoxOk 4 ⟨420, 421, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_75 :
    m8a_31ba_evBoxOk 4 ⟨421, 422, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_76 :
    m8a_31ba_evBoxOk 4 ⟨422, 423, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_77 :
    m8a_31ba_evBoxOk 4 ⟨423, 424, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_78 :
    m8a_31ba_evBoxOk 4 ⟨424, 425, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_79 :
    m8a_31ba_evBoxOk 4 ⟨425, 426, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_80 :
    m8a_31ba_evBoxOk 4 ⟨426, 427, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_81 :
    m8a_31ba_evBoxOk 4 ⟨427, 428, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_82 :
    m8a_31ba_evBoxOk 4 ⟨428, 429, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_83 :
    m8a_31ba_evBoxOk 4 ⟨429, 430, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_84 :
    m8a_31ba_evBoxOk 4 ⟨430, 431, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_85 :
    m8a_31ba_evBoxOk 4 ⟨431, 432, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_86 :
    m8a_31ba_evBoxOk 4 ⟨432, 433, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_87 :
    m8a_31ba_evBoxOk 4 ⟨433, 434, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_88 :
    m8a_31ba_evBoxOk 4 ⟨434, 435, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_89 :
    m8a_31ba_evBoxOk 4 ⟨435, 436, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_90 :
    m8a_31ba_evBoxOk 4 ⟨436, 437, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_91 :
    m8a_31ba_evBoxOk 4 ⟨437, 438, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_92 :
    m8a_31ba_evBoxOk 4 ⟨438, 439, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_93 :
    m8a_31ba_evBoxOk 4 ⟨439, 440, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_94 :
    m8a_31ba_evBoxOk 4 ⟨440, 441, 64, 21, 8, 2⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_95 :
    m8a_31ba_evBoxOk 4 ⟨882, 883, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_96 :
    m8a_31ba_evBoxOk 4 ⟨883, 884, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_97 :
    m8a_31ba_evBoxOk 4 ⟨884, 885, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_98 :
    m8a_31ba_evBoxOk 4 ⟨885, 886, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_99 :
    m8a_31ba_evBoxOk 4 ⟨886, 887, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_100 :
    m8a_31ba_evBoxOk 4 ⟨887, 888, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_101 :
    m8a_31ba_evBoxOk 4 ⟨888, 889, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_102 :
    m8a_31ba_evBoxOk 4 ⟨889, 890, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_103 :
    m8a_31ba_evBoxOk 4 ⟨890, 891, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_104 :
    m8a_31ba_evBoxOk 4 ⟨891, 892, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_105 :
    m8a_31ba_evBoxOk 4 ⟨892, 893, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_106 :
    m8a_31ba_evBoxOk 4 ⟨893, 894, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_107 :
    m8a_31ba_evBoxOk 4 ⟨894, 895, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_108 :
    m8a_31ba_evBoxOk 4 ⟨895, 896, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_109 :
    m8a_31ba_evBoxOk 4 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_110 :
    m8a_31ba_evBoxOk 4 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_111 :
    m8a_31ba_evBoxOk 4 ⟨898, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_112 :
    m8a_31ba_evBoxOk 4 ⟨899, 900, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_113 :
    m8a_31ba_evBoxOk 4 ⟨900, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_114 :
    m8a_31ba_evBoxOk 4 ⟨901, 902, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_115 :
    m8a_31ba_evBoxOk 4 ⟨451, 452, 64, 21, 8, 2⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_116 :
    m8a_31ba_evBoxOk 4 ⟨452, 453, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_117 :
    m8a_31ba_evBoxOk 4 ⟨453, 454, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_118 :
    m8a_31ba_evBoxOk 4 ⟨454, 455, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_119 :
    m8a_31ba_evBoxOk 4 ⟨455, 456, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_120 :
    m8a_31ba_evBoxOk 4 ⟨456, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_121 :
    m8a_31ba_evBoxOk 4 ⟨457, 458, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_122 :
    m8a_31ba_evBoxOk 4 ⟨458, 459, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_123 :
    m8a_31ba_evBoxOk 4 ⟨459, 460, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_124 :
    m8a_31ba_evBoxOk 4 ⟨460, 461, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_125 :
    m8a_31ba_evBoxOk 4 ⟨461, 462, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_126 :
    m8a_31ba_evBoxOk 4 ⟨462, 463, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_127 :
    m8a_31ba_evBoxOk 4 ⟨463, 464, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_128 :
    m8a_31ba_evBoxOk 4 ⟨464, 465, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_129 :
    m8a_31ba_evBoxOk 4 ⟨465, 466, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_130 :
    m8a_31ba_evBoxOk 4 ⟨466, 467, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_131 :
    m8a_31ba_evBoxOk 4 ⟨467, 468, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_132 :
    m8a_31ba_evBoxOk 4 ⟨468, 469, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_133 :
    m8a_31ba_evBoxOk 4 ⟨469, 470, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_134 :
    m8a_31ba_evBoxOk 4 ⟨470, 471, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_135 :
    m8a_31ba_evBoxOk 4 ⟨471, 472, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_136 :
    m8a_31ba_evBoxOk 4 ⟨472, 473, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_137 :
    m8a_31ba_evBoxOk 4 ⟨473, 474, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_138 :
    m8a_31ba_evBoxOk 4 ⟨474, 475, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_139 :
    m8a_31ba_evBoxOk 4 ⟨475, 476, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_140 :
    m8a_31ba_evBoxOk 4 ⟨476, 477, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_141 :
    m8a_31ba_evBoxOk 4 ⟨477, 478, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_142 :
    m8a_31ba_evBoxOk 4 ⟨239, 240, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_143 :
    m8a_31ba_evBoxOk 4 ⟨240, 241, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_144 :
    m8a_31ba_evBoxOk 4 ⟨241, 242, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_145 :
    m8a_31ba_evBoxOk 4 ⟨242, 243, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_146 :
    m8a_31ba_evBoxOk 4 ⟨243, 244, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_147 :
    m8a_31ba_evBoxOk 4 ⟨244, 245, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_148 :
    m8a_31ba_evBoxOk 4 ⟨245, 246, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_149 :
    m8a_31ba_evBoxOk 4 ⟨246, 247, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_150 :
    m8a_31ba_evBoxOk 4 ⟨247, 248, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_151 :
    m8a_31ba_evBoxOk 4 ⟨248, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_152 :
    m8a_31ba_evBoxOk 4 ⟨249, 250, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_153 :
    m8a_31ba_evBoxOk 4 ⟨250, 251, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_154 :
    m8a_31ba_evBoxOk 4 ⟨251, 252, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_155 :
    m8a_31ba_evBoxOk 4 ⟨252, 253, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_156 :
    m8a_31ba_evBoxOk 4 ⟨253, 254, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_157 :
    m8a_31ba_evBoxOk 4 ⟨254, 255, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_158 :
    m8a_31ba_evBoxOk 4 ⟨255, 256, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_159 :
    m8a_31ba_evBoxOk 4 ⟨256, 257, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_160 :
    m8a_31ba_evBoxOk 4 ⟨257, 258, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_161 :
    m8a_31ba_evBoxOk 4 ⟨258, 259, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_162 :
    m8a_31ba_evBoxOk 4 ⟨259, 260, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_163 :
    m8a_31ba_evBoxOk 4 ⟨260, 261, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_164 :
    m8a_31ba_evBoxOk 4 ⟨261, 262, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_165 :
    m8a_31ba_evBoxOk 4 ⟨262, 263, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_166 :
    m8a_31ba_evBoxOk 4 ⟨263, 264, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_167 :
    m8a_31ba_evBoxOk 4 ⟨264, 265, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_168 :
    m8a_31ba_evBoxOk 4 ⟨265, 266, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_169 :
    m8a_31ba_evBoxOk 4 ⟨266, 267, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_170 :
    m8a_31ba_evBoxOk 4 ⟨267, 268, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_171 :
    m8a_31ba_evBoxOk 4 ⟨268, 269, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_172 :
    m8a_31ba_evBoxOk 4 ⟨269, 270, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_173 :
    m8a_31ba_evBoxOk 4 ⟨270, 271, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_174 :
    m8a_31ba_evBoxOk 4 ⟨271, 272, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_175 :
    m8a_31ba_evBoxOk 4 ⟨272, 273, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_176 :
    m8a_31ba_evBoxOk 4 ⟨273, 274, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_177 :
    m8a_31ba_evBoxOk 4 ⟨274, 275, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_178 :
    m8a_31ba_evBoxOk 4 ⟨275, 276, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_179 :
    m8a_31ba_evBoxOk 4 ⟨276, 277, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_180 :
    m8a_31ba_evBoxOk 4 ⟨277, 278, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_181 :
    m8a_31ba_evBoxOk 4 ⟨278, 279, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_182 :
    m8a_31ba_evBoxOk 4 ⟨279, 280, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_183 :
    m8a_31ba_evBoxOk 4 ⟨280, 281, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_184 :
    m8a_31ba_evBoxOk 4 ⟨281, 282, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_185 :
    m8a_31ba_evBoxOk 4 ⟨282, 283, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_186 :
    m8a_31ba_evBoxOk 4 ⟨283, 284, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_187 :
    m8a_31ba_evBoxOk 4 ⟨284, 285, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_188 :
    m8a_31ba_evBoxOk 4 ⟨285, 286, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_189 :
    m8a_31ba_evBoxOk 4 ⟨286, 287, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_190 :
    m8a_31ba_evBoxOk 4 ⟨287, 288, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_191 :
    m8a_31ba_evBoxOk 4 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_192 :
    m8a_31ba_evBoxOk 4 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_193 :
    m8a_31ba_evBoxOk 4 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_194 :
    m8a_31ba_evBoxOk 4 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_195 :
    m8a_31ba_evBoxOk 4 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_196 :
    m8a_31ba_evBoxOk 4 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_197 :
    m8a_31ba_evBoxOk 4 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_198 :
    m8a_31ba_evBoxOk 4 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_199 :
    m8a_31ba_evBoxOk 4 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_200 :
    m8a_31ba_evBoxOk 4 ⟨297, 298, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_201 :
    m8a_31ba_evBoxOk 4 ⟨298, 299, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_202 :
    m8a_31ba_evBoxOk 4 ⟨299, 300, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_203 :
    m8a_31ba_evBoxOk 4 ⟨300, 301, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_204 :
    m8a_31ba_evBoxOk 4 ⟨301, 302, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_205 :
    m8a_31ba_evBoxOk 4 ⟨302, 303, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_206 :
    m8a_31ba_evBoxOk 4 ⟨303, 304, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_207 :
    m8a_31ba_evBoxOk 4 ⟨304, 305, 32, 20, 8, 2⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_208 :
    m8a_31ba_evBoxOk 4 ⟨610, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_209 :
    m8a_31ba_evBoxOk 4 ⟨611, 612, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_210 :
    m8a_31ba_evBoxOk 4 ⟨612, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_211 :
    m8a_31ba_evBoxOk 4 ⟨613, 614, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_212 :
    m8a_31ba_evBoxOk 4 ⟨614, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_213 :
    m8a_31ba_evBoxOk 4 ⟨615, 616, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_214 :
    m8a_31ba_evBoxOk 4 ⟨616, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_215 :
    m8a_31ba_evBoxOk 4 ⟨617, 618, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_216 :
    m8a_31ba_evBoxOk 4 ⟨618, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_217 :
    m8a_31ba_evBoxOk 4 ⟨619, 620, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_218 :
    m8a_31ba_evBoxOk 4 ⟨620, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_219 :
    m8a_31ba_evBoxOk 4 ⟨621, 622, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_220 :
    m8a_31ba_evBoxOk 4 ⟨622, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_221 :
    m8a_31ba_evBoxOk 4 ⟨623, 624, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_222 :
    m8a_31ba_evBoxOk 4 ⟨624, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_223 :
    m8a_31ba_evBoxOk 4 ⟨625, 626, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_224 :
    m8a_31ba_evBoxOk 4 ⟨626, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_225 :
    m8a_31ba_evBoxOk 4 ⟨627, 628, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_226 :
    m8a_31ba_evBoxOk 4 ⟨628, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_227 :
    m8a_31ba_evBoxOk 4 ⟨629, 630, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_228 :
    m8a_31ba_evBoxOk 4 ⟨630, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_229 :
    m8a_31ba_evBoxOk 4 ⟨631, 632, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_230 :
    m8a_31ba_evBoxOk 4 ⟨632, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_231 :
    m8a_31ba_evBoxOk 4 ⟨633, 634, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_232 :
    m8a_31ba_evBoxOk 4 ⟨317, 318, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_233 :
    m8a_31ba_evBoxOk 4 ⟨318, 319, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_234 :
    m8a_31ba_evBoxOk 4 ⟨319, 320, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_235 :
    m8a_31ba_evBoxOk 4 ⟨320, 321, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_236 :
    m8a_31ba_evBoxOk 4 ⟨321, 322, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_237 :
    m8a_31ba_evBoxOk 4 ⟨322, 323, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_238 :
    m8a_31ba_evBoxOk 4 ⟨323, 324, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_239 :
    m8a_31ba_evBoxOk 4 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_240 :
    m8a_31ba_evBoxOk 4 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_241 :
    m8a_31ba_evBoxOk 4 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_242 :
    m8a_31ba_evBoxOk 4 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_243 :
    m8a_31ba_evBoxOk 4 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_244 :
    m8a_31ba_evBoxOk 4 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_245 :
    m8a_31ba_evBoxOk 4 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_246 :
    m8a_31ba_evBoxOk 4 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_247 :
    m8a_31ba_evBoxOk 4 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_248 :
    m8a_31ba_evBoxOk 4 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_249 :
    m8a_31ba_evBoxOk 4 ⟨334, 335, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_250 :
    m8a_31ba_evBoxOk 4 ⟨335, 337, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_251 :
    m8a_31ba_evBoxOk 4 ⟨337, 339, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_252 :
    m8a_31ba_evBoxOk 4 ⟨339, 341, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_253 :
    m8a_31ba_evBoxOk 4 ⟨341, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_254 :
    m8a_31ba_evBoxOk 4 ⟨343, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_255 :
    m8a_31ba_evBoxOk 4 ⟨345, 347, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_256 :
    m8a_31ba_evBoxOk 4 ⟨347, 349, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_257 :
    m8a_31ba_evBoxOk 4 ⟨349, 351, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_258 :
    m8a_31ba_evBoxOk 4 ⟨351, 353, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_259 :
    m8a_31ba_evBoxOk 4 ⟨353, 355, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_260 :
    m8a_31ba_evBoxOk 4 ⟨355, 357, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_261 :
    m8a_31ba_evBoxOk 4 ⟨357, 359, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_262 :
    m8a_31ba_evBoxOk 4 ⟨359, 361, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_263 :
    m8a_31ba_evBoxOk 4 ⟨361, 363, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_264 :
    m8a_31ba_evBoxOk 4 ⟨363, 365, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_265 :
    m8a_31ba_evBoxOk 4 ⟨365, 367, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_266 :
    m8a_31ba_evBoxOk 4 ⟨367, 371, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_267 :
    m8a_31ba_evBoxOk 4 ⟨371, 375, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_268 :
    m8a_31ba_evBoxOk 4 ⟨375, 379, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_269 :
    m8a_31ba_evBoxOk 4 ⟨379, 383, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_270 :
    m8a_31ba_evBoxOk 4 ⟨383, 387, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_271 :
    m8a_31ba_evBoxOk 4 ⟨387, 391, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_272 :
    m8a_31ba_evBoxOk 4 ⟨391, 395, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_273 :
    m8a_31ba_evBoxOk 4 ⟨395, 399, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_274 :
    m8a_31ba_evBoxOk 4 ⟨399, 403, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_275 :
    m8a_31ba_evBoxOk 4 ⟨403, 407, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_276 :
    m8a_31ba_evBoxOk 4 ⟨407, 411, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_277 :
    m8a_31ba_evBoxOk 4 ⟨411, 415, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_278 :
    m8a_31ba_evBoxOk 4 ⟨415, 419, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_279 :
    m8a_31ba_evBoxOk 4 ⟨419, 423, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_280 :
    m8a_31ba_evBoxOk 4 ⟨423, 427, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_281 :
    m8a_31ba_evBoxOk 4 ⟨427, 431, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_282 :
    m8a_31ba_evBoxOk 4 ⟨431, 435, 32, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_283 :
    m8a_31ba_evBoxOk 4 ⟨435, 443, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_284 :
    m8a_31ba_evBoxOk 4 ⟨443, 451, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_285 :
    m8a_31ba_evBoxOk 4 ⟨451, 459, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_286 :
    m8a_31ba_evBoxOk 4 ⟨459, 467, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_287 :
    m8a_31ba_evBoxOk 4 ⟨467, 475, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_288 :
    m8a_31ba_evBoxOk 4 ⟨475, 483, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_289 :
    m8a_31ba_evBoxOk 4 ⟨483, 491, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_290 :
    m8a_31ba_evBoxOk 4 ⟨491, 499, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_291 :
    m8a_31ba_evBoxOk 4 ⟨499, 507, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_292 :
    m8a_31ba_evBoxOk 4 ⟨507, 515, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_293 :
    m8a_31ba_evBoxOk 4 ⟨515, 523, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_294 :
    m8a_31ba_evBoxOk 4 ⟨523, 531, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_295 :
    m8a_31ba_evBoxOk 4 ⟨531, 539, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_296 :
    m8a_31ba_evBoxOk 4 ⟨539, 547, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_297 :
    m8a_31ba_evBoxOk 4 ⟨547, 555, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_298 :
    m8a_31ba_evBoxOk 4 ⟨555, 563, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_299 :
    m8a_31ba_evBoxOk 4 ⟨563, 571, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_300 :
    m8a_31ba_evBoxOk 4 ⟨571, 587, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_301 :
    m8a_31ba_evBoxOk 4 ⟨587, 603, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_302 :
    m8a_31ba_evBoxOk 4 ⟨603, 619, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_303 :
    m8a_31ba_evBoxOk 4 ⟨619, 635, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_304 :
    m8a_31ba_evBoxOk 4 ⟨635, 651, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_305 :
    m8a_31ba_evBoxOk 4 ⟨651, 667, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_306 :
    m8a_31ba_evBoxOk 4 ⟨667, 683, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_307 :
    m8a_31ba_evBoxOk 4 ⟨683, 699, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_308 :
    m8a_31ba_evBoxOk 4 ⟨699, 715, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_309 :
    m8a_31ba_evBoxOk 4 ⟨715, 731, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_310 :
    m8a_31ba_evBoxOk 4 ⟨731, 747, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_311 :
    m8a_31ba_evBoxOk 4 ⟨747, 763, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_312 :
    m8a_31ba_evBoxOk 4 ⟨763, 779, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_313 :
    m8a_31ba_evBoxOk 4 ⟨779, 795, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_314 :
    m8a_31ba_evBoxOk 4 ⟨795, 811, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_315 :
    m8a_31ba_evBoxOk 4 ⟨811, 827, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_316 :
    m8a_31ba_evBoxOk 4 ⟨827, 843, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_317 :
    m8a_31ba_evBoxOk 4 ⟨843, 859, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_318 :
    m8a_31ba_evBoxOk 4 ⟨859, 891, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_319 :
    m8a_31ba_evBoxOk 4 ⟨891, 923, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_320 :
    m8a_31ba_evBoxOk 4 ⟨923, 955, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_321 :
    m8a_31ba_evBoxOk 4 ⟨955, 987, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_322 :
    m8a_31ba_evBoxOk 4 ⟨987, 1019, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_323 :
    m8a_31ba_evBoxOk 4 ⟨1019, 1051, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_324 :
    m8a_31ba_evBoxOk 4 ⟨1051, 1083, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_325 :
    m8a_31ba_evBoxOk 4 ⟨1083, 1115, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_326 :
    m8a_31ba_evBoxOk 4 ⟨1115, 1147, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_327 :
    m8a_31ba_evBoxOk 4 ⟨1147, 1179, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_328 :
    m8a_31ba_evBoxOk 4 ⟨1179, 1211, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_329 :
    m8a_31ba_evBoxOk 4 ⟨1211, 1243, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_330 :
    m8a_31ba_evBoxOk 4 ⟨1243, 1275, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_331 :
    m8a_31ba_evBoxOk 4 ⟨1275, 1307, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_332 :
    m8a_31ba_evBoxOk 4 ⟨1307, 1339, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_333 :
    m8a_31ba_evBoxOk 4 ⟨1339, 1371, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_334 :
    m8a_31ba_evBoxOk 4 ⟨1371, 1403, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_335 :
    m8a_31ba_evBoxOk 4 ⟨1403, 1435, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_336 :
    m8a_31ba_evBoxOk 4 ⟨1435, 1467, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_337 :
    m8a_31ba_evBoxOk 4 ⟨1467, 1531, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_338 :
    m8a_31ba_evBoxOk 4 ⟨1531, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_31ba_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_m11 m8a_31ba_m12 m8a_31ba_m22
      m8a_31ba_m11Col m8a_31ba_m12Col m8a_31ba_m22Col
      m8a_31ba_hsI m8a_31ba_hσI m8a_31ba_heI
      4 48 1
      199 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_m11 m8a_31ba_m12 m8a_31ba_m22
      m8a_31ba_m11Col m8a_31ba_m12Col m8a_31ba_m22Col
      m8a_31ba_hsI m8a_31ba_hσI m8a_31ba_heI
      4 48 1
      5 1 (m8a_31ba_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_59 <|
  hr
private theorem m8a_31ba_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_m11 m8a_31ba_m12 m8a_31ba_m22
      m8a_31ba_m11Col m8a_31ba_m12Col m8a_31ba_m22Col
      m8a_31ba_hsI m8a_31ba_hσI m8a_31ba_heI
      4 48 1
      456 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_m11 m8a_31ba_m12 m8a_31ba_m22
      m8a_31ba_m11Col m8a_31ba_m12Col m8a_31ba_m22Col
      m8a_31ba_hsI m8a_31ba_hσI m8a_31ba_heI
      4 48 1
      199 32 (m8a_31ba_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_119 <|
  hr
private theorem m8a_31ba_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_m11 m8a_31ba_m12 m8a_31ba_m22
      m8a_31ba_m11Col m8a_31ba_m12Col m8a_31ba_m22Col
      m8a_31ba_hsI m8a_31ba_hσI m8a_31ba_heI
      4 48 1
      277 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_m11 m8a_31ba_m12 m8a_31ba_m22
      m8a_31ba_m11Col m8a_31ba_m12Col m8a_31ba_m22Col
      m8a_31ba_hsI m8a_31ba_hσI m8a_31ba_heI
      4 48 1
      456 64 (m8a_31ba_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_179 <|
  hr
private theorem m8a_31ba_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_m11 m8a_31ba_m12 m8a_31ba_m22
      m8a_31ba_m11Col m8a_31ba_m12Col m8a_31ba_m22Col
      m8a_31ba_hsI m8a_31ba_hσI m8a_31ba_heI
      4 48 1
      325 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_m11 m8a_31ba_m12 m8a_31ba_m22
      m8a_31ba_m11Col m8a_31ba_m12Col m8a_31ba_m22Col
      m8a_31ba_hsI m8a_31ba_hσI m8a_31ba_heI
      4 48 1
      277 32 (m8a_31ba_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_239 <|
  hr
private theorem m8a_31ba_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_m11 m8a_31ba_m12 m8a_31ba_m22
      m8a_31ba_m11Col m8a_31ba_m12Col m8a_31ba_m22Col
      m8a_31ba_hsI m8a_31ba_hσI m8a_31ba_heI
      4 48 1
      571 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_m11 m8a_31ba_m12 m8a_31ba_m22
      m8a_31ba_m11Col m8a_31ba_m12Col m8a_31ba_m22Col
      m8a_31ba_hsI m8a_31ba_hσI m8a_31ba_heI
      4 48 1
      325 32 (m8a_31ba_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_299 <|
  hr
private theorem m8a_31ba_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_m11 m8a_31ba_m12 m8a_31ba_m22
      m8a_31ba_m11Col m8a_31ba_m12Col m8a_31ba_m22Col
      m8a_31ba_hsI m8a_31ba_hσI m8a_31ba_heI
      4 48 1
      571 32 m8a_31ba_ev4_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_ev4_338 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8a_31ba_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_m11 m8a_31ba_m12 m8a_31ba_m22
      m8a_31ba_m11Col m8a_31ba_m12Col m8a_31ba_m22Col
      m8a_31ba_hsI m8a_31ba_hσI m8a_31ba_heI
      4 48 1
      5 1 m8a_31ba_ev4_boxes = true :=
  m8a_31ba_ev4_ok_s0 <|
  m8a_31ba_ev4_ok_s1 <|
  m8a_31ba_ev4_ok_s2 <|
  m8a_31ba_ev4_ok_s3 <|
  m8a_31ba_ev4_ok_s4 <|
  m8a_31ba_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
