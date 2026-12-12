/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B13bCore

/-!
# Mixed Even Chunk 2 for `[0.515,0.516]x[1.3475,1.35]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m8b_13b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_13b_ev4_0 :
    m8b_13b_evBoxOk 4 ⟨320, 321, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_1 :
    m8b_13b_evBoxOk 4 ⟨321, 322, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_2 :
    m8b_13b_evBoxOk 4 ⟨322, 323, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_3 :
    m8b_13b_evBoxOk 4 ⟨323, 324, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_4 :
    m8b_13b_evBoxOk 4 ⟨324, 325, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_5 :
    m8b_13b_evBoxOk 4 ⟨325, 326, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_6 :
    m8b_13b_evBoxOk 4 ⟨326, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_7 :
    m8b_13b_evBoxOk 4 ⟨327, 328, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_8 :
    m8b_13b_evBoxOk 4 ⟨328, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_9 :
    m8b_13b_evBoxOk 4 ⟨329, 330, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_10 :
    m8b_13b_evBoxOk 4 ⟨330, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_11 :
    m8b_13b_evBoxOk 4 ⟨331, 332, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_12 :
    m8b_13b_evBoxOk 4 ⟨332, 333, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_13 :
    m8b_13b_evBoxOk 4 ⟨666, 667, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_14 :
    m8b_13b_evBoxOk 4 ⟨667, 668, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_15 :
    m8b_13b_evBoxOk 4 ⟨668, 669, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_16 :
    m8b_13b_evBoxOk 4 ⟨669, 670, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_17 :
    m8b_13b_evBoxOk 4 ⟨670, 671, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_18 :
    m8b_13b_evBoxOk 4 ⟨671, 672, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_19 :
    m8b_13b_evBoxOk 4 ⟨672, 673, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_20 :
    m8b_13b_evBoxOk 4 ⟨673, 674, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_21 :
    m8b_13b_evBoxOk 4 ⟨674, 675, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_22 :
    m8b_13b_evBoxOk 4 ⟨675, 676, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_23 :
    m8b_13b_evBoxOk 4 ⟨676, 677, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_24 :
    m8b_13b_evBoxOk 4 ⟨677, 678, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_25 :
    m8b_13b_evBoxOk 4 ⟨678, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_26 :
    m8b_13b_evBoxOk 4 ⟨679, 680, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_27 :
    m8b_13b_evBoxOk 4 ⟨340, 341, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_28 :
    m8b_13b_evBoxOk 4 ⟨341, 342, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_29 :
    m8b_13b_evBoxOk 4 ⟨342, 343, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_30 :
    m8b_13b_evBoxOk 4 ⟨343, 344, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_31 :
    m8b_13b_evBoxOk 4 ⟨344, 345, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_32 :
    m8b_13b_evBoxOk 4 ⟨345, 346, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_33 :
    m8b_13b_evBoxOk 4 ⟨346, 347, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_34 :
    m8b_13b_evBoxOk 4 ⟨347, 348, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_35 :
    m8b_13b_evBoxOk 4 ⟨348, 349, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_36 :
    m8b_13b_evBoxOk 4 ⟨349, 350, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_37 :
    m8b_13b_evBoxOk 4 ⟨350, 351, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_38 :
    m8b_13b_evBoxOk 4 ⟨351, 352, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_39 :
    m8b_13b_evBoxOk 4 ⟨176, 177, 32, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_40 :
    m8b_13b_evBoxOk 4 ⟨177, 178, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_41 :
    m8b_13b_evBoxOk 4 ⟨178, 179, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_42 :
    m8b_13b_evBoxOk 4 ⟨179, 180, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_43 :
    m8b_13b_evBoxOk 4 ⟨180, 181, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_44 :
    m8b_13b_evBoxOk 4 ⟨181, 182, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_45 :
    m8b_13b_evBoxOk 4 ⟨182, 183, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_46 :
    m8b_13b_evBoxOk 4 ⟨183, 184, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_47 :
    m8b_13b_evBoxOk 4 ⟨184, 185, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_48 :
    m8b_13b_evBoxOk 4 ⟨185, 186, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_49 :
    m8b_13b_evBoxOk 4 ⟨186, 187, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_50 :
    m8b_13b_evBoxOk 4 ⟨187, 188, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_51 :
    m8b_13b_evBoxOk 4 ⟨188, 189, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_52 :
    m8b_13b_evBoxOk 4 ⟨189, 190, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_53 :
    m8b_13b_evBoxOk 4 ⟨190, 191, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_54 :
    m8b_13b_evBoxOk 4 ⟨191, 192, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_55 :
    m8b_13b_evBoxOk 4 ⟨192, 193, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_56 :
    m8b_13b_evBoxOk 4 ⟨193, 194, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_57 :
    m8b_13b_evBoxOk 4 ⟨194, 195, 32, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_58 :
    m8b_13b_evBoxOk 4 ⟨390, 391, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_59 :
    m8b_13b_evBoxOk 4 ⟨391, 392, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_60 :
    m8b_13b_evBoxOk 4 ⟨392, 393, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_61 :
    m8b_13b_evBoxOk 4 ⟨393, 394, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_62 :
    m8b_13b_evBoxOk 4 ⟨394, 395, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_63 :
    m8b_13b_evBoxOk 4 ⟨395, 396, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_64 :
    m8b_13b_evBoxOk 4 ⟨396, 397, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_65 :
    m8b_13b_evBoxOk 4 ⟨397, 398, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_66 :
    m8b_13b_evBoxOk 4 ⟨398, 399, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_67 :
    m8b_13b_evBoxOk 4 ⟨399, 400, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_68 :
    m8b_13b_evBoxOk 4 ⟨400, 401, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_69 :
    m8b_13b_evBoxOk 4 ⟨401, 402, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_70 :
    m8b_13b_evBoxOk 4 ⟨402, 403, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_71 :
    m8b_13b_evBoxOk 4 ⟨403, 404, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_72 :
    m8b_13b_evBoxOk 4 ⟨404, 405, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_73 :
    m8b_13b_evBoxOk 4 ⟨405, 406, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_74 :
    m8b_13b_evBoxOk 4 ⟨406, 407, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_75 :
    m8b_13b_evBoxOk 4 ⟨407, 408, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_76 :
    m8b_13b_evBoxOk 4 ⟨408, 409, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_77 :
    m8b_13b_evBoxOk 4 ⟨409, 410, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_78 :
    m8b_13b_evBoxOk 4 ⟨410, 411, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_79 :
    m8b_13b_evBoxOk 4 ⟨411, 412, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_80 :
    m8b_13b_evBoxOk 4 ⟨412, 413, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_81 :
    m8b_13b_evBoxOk 4 ⟨413, 414, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_82 :
    m8b_13b_evBoxOk 4 ⟨414, 415, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_83 :
    m8b_13b_evBoxOk 4 ⟨415, 416, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_84 :
    m8b_13b_evBoxOk 4 ⟨416, 417, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_85 :
    m8b_13b_evBoxOk 4 ⟨417, 418, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_86 :
    m8b_13b_evBoxOk 4 ⟨418, 419, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_87 :
    m8b_13b_evBoxOk 4 ⟨419, 420, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_88 :
    m8b_13b_evBoxOk 4 ⟨420, 421, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_89 :
    m8b_13b_evBoxOk 4 ⟨421, 422, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_90 :
    m8b_13b_evBoxOk 4 ⟨422, 423, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_91 :
    m8b_13b_evBoxOk 4 ⟨423, 424, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_92 :
    m8b_13b_evBoxOk 4 ⟨424, 425, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_93 :
    m8b_13b_evBoxOk 4 ⟨425, 426, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_94 :
    m8b_13b_evBoxOk 4 ⟨426, 427, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_95 :
    m8b_13b_evBoxOk 4 ⟨427, 428, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_96 :
    m8b_13b_evBoxOk 4 ⟨428, 429, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_97 :
    m8b_13b_evBoxOk 4 ⟨429, 430, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_98 :
    m8b_13b_evBoxOk 4 ⟨430, 431, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_99 :
    m8b_13b_evBoxOk 4 ⟨431, 432, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_100 :
    m8b_13b_evBoxOk 4 ⟨432, 433, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_101 :
    m8b_13b_evBoxOk 4 ⟨433, 434, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_102 :
    m8b_13b_evBoxOk 4 ⟨434, 435, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_103 :
    m8b_13b_evBoxOk 4 ⟨435, 436, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_104 :
    m8b_13b_evBoxOk 4 ⟨436, 437, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_105 :
    m8b_13b_evBoxOk 4 ⟨437, 438, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_106 :
    m8b_13b_evBoxOk 4 ⟨438, 439, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_107 :
    m8b_13b_evBoxOk 4 ⟨439, 440, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_108 :
    m8b_13b_evBoxOk 4 ⟨440, 441, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_109 :
    m8b_13b_evBoxOk 4 ⟨441, 442, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_110 :
    m8b_13b_evBoxOk 4 ⟨442, 443, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_111 :
    m8b_13b_evBoxOk 4 ⟨443, 444, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_112 :
    m8b_13b_evBoxOk 4 ⟨444, 445, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_113 :
    m8b_13b_evBoxOk 4 ⟨445, 446, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_114 :
    m8b_13b_evBoxOk 4 ⟨446, 447, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_115 :
    m8b_13b_evBoxOk 4 ⟨447, 448, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_116 :
    m8b_13b_evBoxOk 4 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_117 :
    m8b_13b_evBoxOk 4 ⟨449, 450, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_118 :
    m8b_13b_evBoxOk 4 ⟨450, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_119 :
    m8b_13b_evBoxOk 4 ⟨451, 452, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_120 :
    m8b_13b_evBoxOk 4 ⟨452, 453, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_121 :
    m8b_13b_evBoxOk 4 ⟨453, 454, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_122 :
    m8b_13b_evBoxOk 4 ⟨454, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_123 :
    m8b_13b_evBoxOk 4 ⟨455, 456, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_124 :
    m8b_13b_evBoxOk 4 ⟨456, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_125 :
    m8b_13b_evBoxOk 4 ⟨457, 458, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_126 :
    m8b_13b_evBoxOk 4 ⟨458, 459, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_127 :
    m8b_13b_evBoxOk 4 ⟨459, 460, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_128 :
    m8b_13b_evBoxOk 4 ⟨460, 461, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_129 :
    m8b_13b_evBoxOk 4 ⟨461, 462, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_130 :
    m8b_13b_evBoxOk 4 ⟨462, 463, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_131 :
    m8b_13b_evBoxOk 4 ⟨463, 464, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_132 :
    m8b_13b_evBoxOk 4 ⟨464, 465, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_133 :
    m8b_13b_evBoxOk 4 ⟨465, 466, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_134 :
    m8b_13b_evBoxOk 4 ⟨466, 467, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_135 :
    m8b_13b_evBoxOk 4 ⟨467, 468, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_136 :
    m8b_13b_evBoxOk 4 ⟨468, 469, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_137 :
    m8b_13b_evBoxOk 4 ⟨469, 470, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_138 :
    m8b_13b_evBoxOk 4 ⟨470, 471, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_139 :
    m8b_13b_evBoxOk 4 ⟨471, 472, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_140 :
    m8b_13b_evBoxOk 4 ⟨472, 473, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_141 :
    m8b_13b_evBoxOk 4 ⟨473, 474, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_142 :
    m8b_13b_evBoxOk 4 ⟨474, 475, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_143 :
    m8b_13b_evBoxOk 4 ⟨475, 476, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_144 :
    m8b_13b_evBoxOk 4 ⟨476, 477, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_145 :
    m8b_13b_evBoxOk 4 ⟨477, 478, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_146 :
    m8b_13b_evBoxOk 4 ⟨478, 479, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_147 :
    m8b_13b_evBoxOk 4 ⟨479, 480, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_148 :
    m8b_13b_evBoxOk 4 ⟨480, 481, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_149 :
    m8b_13b_evBoxOk 4 ⟨481, 482, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_150 :
    m8b_13b_evBoxOk 4 ⟨482, 483, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_151 :
    m8b_13b_evBoxOk 4 ⟨483, 484, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_152 :
    m8b_13b_evBoxOk 4 ⟨484, 485, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_153 :
    m8b_13b_evBoxOk 4 ⟨485, 486, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_154 :
    m8b_13b_evBoxOk 4 ⟨486, 487, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_155 :
    m8b_13b_evBoxOk 4 ⟨487, 488, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_156 :
    m8b_13b_evBoxOk 4 ⟨488, 489, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_157 :
    m8b_13b_evBoxOk 4 ⟨489, 490, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_158 :
    m8b_13b_evBoxOk 4 ⟨490, 491, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_159 :
    m8b_13b_evBoxOk 4 ⟨491, 492, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_160 :
    m8b_13b_evBoxOk 4 ⟨492, 493, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_161 :
    m8b_13b_evBoxOk 4 ⟨493, 494, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_162 :
    m8b_13b_evBoxOk 4 ⟨494, 495, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_163 :
    m8b_13b_evBoxOk 4 ⟨495, 496, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_164 :
    m8b_13b_evBoxOk 4 ⟨496, 497, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_165 :
    m8b_13b_evBoxOk 4 ⟨497, 498, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_166 :
    m8b_13b_evBoxOk 4 ⟨498, 499, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_167 :
    m8b_13b_evBoxOk 4 ⟨499, 500, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_168 :
    m8b_13b_evBoxOk 4 ⟨500, 501, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_169 :
    m8b_13b_evBoxOk 4 ⟨501, 502, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_170 :
    m8b_13b_evBoxOk 4 ⟨502, 503, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_171 :
    m8b_13b_evBoxOk 4 ⟨503, 504, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_172 :
    m8b_13b_evBoxOk 4 ⟨504, 505, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_173 :
    m8b_13b_evBoxOk 4 ⟨505, 506, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_174 :
    m8b_13b_evBoxOk 4 ⟨506, 507, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_175 :
    m8b_13b_evBoxOk 4 ⟨507, 508, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_176 :
    m8b_13b_evBoxOk 4 ⟨508, 509, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_177 :
    m8b_13b_evBoxOk 4 ⟨509, 510, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_178 :
    m8b_13b_evBoxOk 4 ⟨510, 511, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_179 :
    m8b_13b_evBoxOk 4 ⟨511, 512, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_180 :
    m8b_13b_evBoxOk 4 ⟨512, 513, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_181 :
    m8b_13b_evBoxOk 4 ⟨513, 514, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_182 :
    m8b_13b_evBoxOk 4 ⟨514, 515, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_183 :
    m8b_13b_evBoxOk 4 ⟨515, 516, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_184 :
    m8b_13b_evBoxOk 4 ⟨516, 517, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_185 :
    m8b_13b_evBoxOk 4 ⟨517, 518, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_186 :
    m8b_13b_evBoxOk 4 ⟨518, 519, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_187 :
    m8b_13b_evBoxOk 4 ⟨519, 520, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_188 :
    m8b_13b_evBoxOk 4 ⟨520, 521, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_189 :
    m8b_13b_evBoxOk 4 ⟨521, 522, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_190 :
    m8b_13b_evBoxOk 4 ⟨522, 523, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_191 :
    m8b_13b_evBoxOk 4 ⟨523, 524, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_192 :
    m8b_13b_evBoxOk 4 ⟨524, 525, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_193 :
    m8b_13b_evBoxOk 4 ⟨525, 526, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_194 :
    m8b_13b_evBoxOk 4 ⟨526, 527, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_195 :
    m8b_13b_evBoxOk 4 ⟨527, 528, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_196 :
    m8b_13b_evBoxOk 4 ⟨528, 529, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_197 :
    m8b_13b_evBoxOk 4 ⟨529, 530, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_198 :
    m8b_13b_evBoxOk 4 ⟨530, 531, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_199 :
    m8b_13b_evBoxOk 4 ⟨531, 532, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_200 :
    m8b_13b_evBoxOk 4 ⟨532, 533, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_201 :
    m8b_13b_evBoxOk 4 ⟨533, 534, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_202 :
    m8b_13b_evBoxOk 4 ⟨534, 535, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_203 :
    m8b_13b_evBoxOk 4 ⟨535, 536, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_204 :
    m8b_13b_evBoxOk 4 ⟨536, 537, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_205 :
    m8b_13b_evBoxOk 4 ⟨537, 538, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_206 :
    m8b_13b_evBoxOk 4 ⟨538, 539, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_207 :
    m8b_13b_evBoxOk 4 ⟨539, 540, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_208 :
    m8b_13b_evBoxOk 4 ⟨540, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_209 :
    m8b_13b_evBoxOk 4 ⟨541, 542, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_210 :
    m8b_13b_evBoxOk 4 ⟨542, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_211 :
    m8b_13b_evBoxOk 4 ⟨543, 544, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_212 :
    m8b_13b_evBoxOk 4 ⟨544, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_213 :
    m8b_13b_evBoxOk 4 ⟨545, 546, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_214 :
    m8b_13b_evBoxOk 4 ⟨546, 547, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_215 :
    m8b_13b_evBoxOk 4 ⟨547, 548, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_216 :
    m8b_13b_evBoxOk 4 ⟨548, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_217 :
    m8b_13b_evBoxOk 4 ⟨549, 550, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_218 :
    m8b_13b_evBoxOk 4 ⟨550, 551, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_219 :
    m8b_13b_evBoxOk 4 ⟨551, 552, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_220 :
    m8b_13b_evBoxOk 4 ⟨552, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_221 :
    m8b_13b_evBoxOk 4 ⟨553, 554, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_222 :
    m8b_13b_evBoxOk 4 ⟨554, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_223 :
    m8b_13b_evBoxOk 4 ⟨555, 556, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_224 :
    m8b_13b_evBoxOk 4 ⟨556, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_225 :
    m8b_13b_evBoxOk 4 ⟨557, 558, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_226 :
    m8b_13b_evBoxOk 4 ⟨558, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_227 :
    m8b_13b_evBoxOk 4 ⟨559, 560, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_228 :
    m8b_13b_evBoxOk 4 ⟨560, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_229 :
    m8b_13b_evBoxOk 4 ⟨561, 562, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_230 :
    m8b_13b_evBoxOk 4 ⟨562, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_231 :
    m8b_13b_evBoxOk 4 ⟨563, 564, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_232 :
    m8b_13b_evBoxOk 4 ⟨564, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_233 :
    m8b_13b_evBoxOk 4 ⟨565, 566, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_234 :
    m8b_13b_evBoxOk 4 ⟨566, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_235 :
    m8b_13b_evBoxOk 4 ⟨567, 568, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_236 :
    m8b_13b_evBoxOk 4 ⟨568, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_237 :
    m8b_13b_evBoxOk 4 ⟨569, 570, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_238 :
    m8b_13b_evBoxOk 4 ⟨570, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_239 :
    m8b_13b_evBoxOk 4 ⟨571, 572, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_240 :
    m8b_13b_evBoxOk 4 ⟨572, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_241 :
    m8b_13b_evBoxOk 4 ⟨573, 574, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_242 :
    m8b_13b_evBoxOk 4 ⟨574, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_243 :
    m8b_13b_evBoxOk 4 ⟨575, 576, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_244 :
    m8b_13b_evBoxOk 4 ⟨576, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_245 :
    m8b_13b_evBoxOk 4 ⟨577, 578, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_246 :
    m8b_13b_evBoxOk 4 ⟨578, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_247 :
    m8b_13b_evBoxOk 4 ⟨579, 580, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_248 :
    m8b_13b_evBoxOk 4 ⟨580, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_249 :
    m8b_13b_evBoxOk 4 ⟨581, 582, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_250 :
    m8b_13b_evBoxOk 4 ⟨582, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_251 :
    m8b_13b_evBoxOk 4 ⟨583, 584, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_252 :
    m8b_13b_evBoxOk 4 ⟨584, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_253 :
    m8b_13b_evBoxOk 4 ⟨585, 586, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_254 :
    m8b_13b_evBoxOk 4 ⟨586, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_255 :
    m8b_13b_evBoxOk 4 ⟨587, 588, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_256 :
    m8b_13b_evBoxOk 4 ⟨588, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_257 :
    m8b_13b_evBoxOk 4 ⟨589, 590, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_258 :
    m8b_13b_evBoxOk 4 ⟨590, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_259 :
    m8b_13b_evBoxOk 4 ⟨591, 592, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_260 :
    m8b_13b_evBoxOk 4 ⟨592, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_261 :
    m8b_13b_evBoxOk 4 ⟨593, 594, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_262 :
    m8b_13b_evBoxOk 4 ⟨594, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_263 :
    m8b_13b_evBoxOk 4 ⟨595, 596, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_264 :
    m8b_13b_evBoxOk 4 ⟨596, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_265 :
    m8b_13b_evBoxOk 4 ⟨597, 598, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_266 :
    m8b_13b_evBoxOk 4 ⟨598, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_267 :
    m8b_13b_evBoxOk 4 ⟨599, 600, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_268 :
    m8b_13b_evBoxOk 4 ⟨600, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_269 :
    m8b_13b_evBoxOk 4 ⟨601, 602, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_270 :
    m8b_13b_evBoxOk 4 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_271 :
    m8b_13b_evBoxOk 4 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_272 :
    m8b_13b_evBoxOk 4 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_273 :
    m8b_13b_evBoxOk 4 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_274 :
    m8b_13b_evBoxOk 4 ⟨606, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_275 :
    m8b_13b_evBoxOk 4 ⟨607, 608, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_276 :
    m8b_13b_evBoxOk 4 ⟨608, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_277 :
    m8b_13b_evBoxOk 4 ⟨609, 610, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_278 :
    m8b_13b_evBoxOk 4 ⟨610, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_279 :
    m8b_13b_evBoxOk 4 ⟨611, 612, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_280 :
    m8b_13b_evBoxOk 4 ⟨612, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_281 :
    m8b_13b_evBoxOk 4 ⟨613, 614, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_282 :
    m8b_13b_evBoxOk 4 ⟨614, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_283 :
    m8b_13b_evBoxOk 4 ⟨615, 616, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_284 :
    m8b_13b_evBoxOk 4 ⟨616, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_285 :
    m8b_13b_evBoxOk 4 ⟨617, 618, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_286 :
    m8b_13b_evBoxOk 4 ⟨618, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_287 :
    m8b_13b_evBoxOk 4 ⟨619, 620, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_288 :
    m8b_13b_evBoxOk 4 ⟨620, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_289 :
    m8b_13b_evBoxOk 4 ⟨621, 622, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_290 :
    m8b_13b_evBoxOk 4 ⟨622, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_291 :
    m8b_13b_evBoxOk 4 ⟨623, 624, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_292 :
    m8b_13b_evBoxOk 4 ⟨624, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_293 :
    m8b_13b_evBoxOk 4 ⟨625, 626, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_294 :
    m8b_13b_evBoxOk 4 ⟨626, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_295 :
    m8b_13b_evBoxOk 4 ⟨627, 628, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_296 :
    m8b_13b_evBoxOk 4 ⟨628, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_297 :
    m8b_13b_evBoxOk 4 ⟨629, 630, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_298 :
    m8b_13b_evBoxOk 4 ⟨630, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_299 :
    m8b_13b_evBoxOk 4 ⟨631, 632, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_300 :
    m8b_13b_evBoxOk 4 ⟨632, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_301 :
    m8b_13b_evBoxOk 4 ⟨633, 634, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_302 :
    m8b_13b_evBoxOk 4 ⟨317, 318, 32, 20, 8, 2⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_303 :
    m8b_13b_evBoxOk 4 ⟨318, 319, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_304 :
    m8b_13b_evBoxOk 4 ⟨319, 320, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_305 :
    m8b_13b_evBoxOk 4 ⟨320, 321, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_306 :
    m8b_13b_evBoxOk 4 ⟨321, 322, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_307 :
    m8b_13b_evBoxOk 4 ⟨322, 323, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_308 :
    m8b_13b_evBoxOk 4 ⟨323, 324, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_309 :
    m8b_13b_evBoxOk 4 ⟨324, 325, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_310 :
    m8b_13b_evBoxOk 4 ⟨325, 326, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_311 :
    m8b_13b_evBoxOk 4 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_312 :
    m8b_13b_evBoxOk 4 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_313 :
    m8b_13b_evBoxOk 4 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_314 :
    m8b_13b_evBoxOk 4 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_315 :
    m8b_13b_evBoxOk 4 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_316 :
    m8b_13b_evBoxOk 4 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_317 :
    m8b_13b_evBoxOk 4 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_318 :
    m8b_13b_evBoxOk 4 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_319 :
    m8b_13b_evBoxOk 4 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_320 :
    m8b_13b_evBoxOk 4 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_321 :
    m8b_13b_evBoxOk 4 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_322 :
    m8b_13b_evBoxOk 4 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_323 :
    m8b_13b_evBoxOk 4 ⟨338, 339, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_324 :
    m8b_13b_evBoxOk 4 ⟨339, 340, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_325 :
    m8b_13b_evBoxOk 4 ⟨340, 341, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_326 :
    m8b_13b_evBoxOk 4 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_327 :
    m8b_13b_evBoxOk 4 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_328 :
    m8b_13b_evBoxOk 4 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_329 :
    m8b_13b_evBoxOk 4 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_330 :
    m8b_13b_evBoxOk 4 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_331 :
    m8b_13b_evBoxOk 4 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_332 :
    m8b_13b_evBoxOk 4 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_333 :
    m8b_13b_evBoxOk 4 ⟨348, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_334 :
    m8b_13b_evBoxOk 4 ⟨349, 351, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_335 :
    m8b_13b_evBoxOk 4 ⟨351, 353, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_336 :
    m8b_13b_evBoxOk 4 ⟨353, 355, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_337 :
    m8b_13b_evBoxOk 4 ⟨355, 357, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_338 :
    m8b_13b_evBoxOk 4 ⟨357, 359, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_339 :
    m8b_13b_evBoxOk 4 ⟨359, 361, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_340 :
    m8b_13b_evBoxOk 4 ⟨361, 363, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_341 :
    m8b_13b_evBoxOk 4 ⟨363, 365, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_342 :
    m8b_13b_evBoxOk 4 ⟨365, 367, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_343 :
    m8b_13b_evBoxOk 4 ⟨367, 369, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_344 :
    m8b_13b_evBoxOk 4 ⟨369, 371, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_345 :
    m8b_13b_evBoxOk 4 ⟨371, 373, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_346 :
    m8b_13b_evBoxOk 4 ⟨373, 375, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_347 :
    m8b_13b_evBoxOk 4 ⟨375, 377, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_348 :
    m8b_13b_evBoxOk 4 ⟨377, 379, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_349 :
    m8b_13b_evBoxOk 4 ⟨379, 381, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_350 :
    m8b_13b_evBoxOk 4 ⟨381, 383, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_351 :
    m8b_13b_evBoxOk 4 ⟨383, 385, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_352 :
    m8b_13b_evBoxOk 4 ⟨385, 387, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_353 :
    m8b_13b_evBoxOk 4 ⟨387, 389, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_354 :
    m8b_13b_evBoxOk 4 ⟨389, 391, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_355 :
    m8b_13b_evBoxOk 4 ⟨391, 393, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_356 :
    m8b_13b_evBoxOk 4 ⟨393, 395, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_357 :
    m8b_13b_evBoxOk 4 ⟨395, 399, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_358 :
    m8b_13b_evBoxOk 4 ⟨399, 403, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_359 :
    m8b_13b_evBoxOk 4 ⟨403, 407, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_360 :
    m8b_13b_evBoxOk 4 ⟨407, 411, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_361 :
    m8b_13b_evBoxOk 4 ⟨411, 415, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_362 :
    m8b_13b_evBoxOk 4 ⟨415, 419, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_363 :
    m8b_13b_evBoxOk 4 ⟨419, 423, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_364 :
    m8b_13b_evBoxOk 4 ⟨423, 427, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_365 :
    m8b_13b_evBoxOk 4 ⟨427, 431, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_366 :
    m8b_13b_evBoxOk 4 ⟨431, 435, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_367 :
    m8b_13b_evBoxOk 4 ⟨435, 439, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_368 :
    m8b_13b_evBoxOk 4 ⟨439, 443, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_369 :
    m8b_13b_evBoxOk 4 ⟨443, 447, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_370 :
    m8b_13b_evBoxOk 4 ⟨447, 451, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_371 :
    m8b_13b_evBoxOk 4 ⟨451, 455, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_372 :
    m8b_13b_evBoxOk 4 ⟨455, 459, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_373 :
    m8b_13b_evBoxOk 4 ⟨459, 463, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_374 :
    m8b_13b_evBoxOk 4 ⟨463, 467, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_375 :
    m8b_13b_evBoxOk 4 ⟨467, 471, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_376 :
    m8b_13b_evBoxOk 4 ⟨471, 475, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_377 :
    m8b_13b_evBoxOk 4 ⟨475, 479, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_378 :
    m8b_13b_evBoxOk 4 ⟨479, 487, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_379 :
    m8b_13b_evBoxOk 4 ⟨487, 495, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_380 :
    m8b_13b_evBoxOk 4 ⟨495, 503, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_381 :
    m8b_13b_evBoxOk 4 ⟨503, 511, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_382 :
    m8b_13b_evBoxOk 4 ⟨511, 519, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_383 :
    m8b_13b_evBoxOk 4 ⟨519, 527, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_384 :
    m8b_13b_evBoxOk 4 ⟨527, 535, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_385 :
    m8b_13b_evBoxOk 4 ⟨535, 543, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_386 :
    m8b_13b_evBoxOk 4 ⟨543, 551, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_387 :
    m8b_13b_evBoxOk 4 ⟨551, 559, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_388 :
    m8b_13b_evBoxOk 4 ⟨559, 567, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_389 :
    m8b_13b_evBoxOk 4 ⟨567, 575, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_390 :
    m8b_13b_evBoxOk 4 ⟨575, 583, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_391 :
    m8b_13b_evBoxOk 4 ⟨583, 591, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_392 :
    m8b_13b_evBoxOk 4 ⟨591, 599, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_393 :
    m8b_13b_evBoxOk 4 ⟨599, 607, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_394 :
    m8b_13b_evBoxOk 4 ⟨607, 615, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_395 :
    m8b_13b_evBoxOk 4 ⟨615, 623, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_396 :
    m8b_13b_evBoxOk 4 ⟨623, 631, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_397 :
    m8b_13b_evBoxOk 4 ⟨631, 639, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_398 :
    m8b_13b_evBoxOk 4 ⟨639, 647, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_399 :
    m8b_13b_evBoxOk 4 ⟨647, 663, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_400 :
    m8b_13b_evBoxOk 4 ⟨663, 679, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_401 :
    m8b_13b_evBoxOk 4 ⟨679, 695, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_402 :
    m8b_13b_evBoxOk 4 ⟨695, 711, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_403 :
    m8b_13b_evBoxOk 4 ⟨711, 727, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_404 :
    m8b_13b_evBoxOk 4 ⟨727, 743, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_405 :
    m8b_13b_evBoxOk 4 ⟨743, 759, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_406 :
    m8b_13b_evBoxOk 4 ⟨759, 775, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_407 :
    m8b_13b_evBoxOk 4 ⟨775, 791, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_408 :
    m8b_13b_evBoxOk 4 ⟨791, 807, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_409 :
    m8b_13b_evBoxOk 4 ⟨807, 823, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_410 :
    m8b_13b_evBoxOk 4 ⟨823, 839, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_411 :
    m8b_13b_evBoxOk 4 ⟨839, 855, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_412 :
    m8b_13b_evBoxOk 4 ⟨855, 871, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_413 :
    m8b_13b_evBoxOk 4 ⟨871, 887, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_414 :
    m8b_13b_evBoxOk 4 ⟨887, 903, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_415 :
    m8b_13b_evBoxOk 4 ⟨903, 919, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_416 :
    m8b_13b_evBoxOk 4 ⟨919, 935, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_417 :
    m8b_13b_evBoxOk 4 ⟨935, 951, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_418 :
    m8b_13b_evBoxOk 4 ⟨951, 967, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_419 :
    m8b_13b_evBoxOk 4 ⟨967, 983, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_420 :
    m8b_13b_evBoxOk 4 ⟨983, 1015, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_421 :
    m8b_13b_evBoxOk 4 ⟨1015, 1047, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_422 :
    m8b_13b_evBoxOk 4 ⟨1047, 1079, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_423 :
    m8b_13b_evBoxOk 4 ⟨1079, 1111, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_424 :
    m8b_13b_evBoxOk 4 ⟨1111, 1143, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_425 :
    m8b_13b_evBoxOk 4 ⟨1143, 1175, 32, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_426 :
    m8b_13b_evBoxOk 4 ⟨1175, 1207, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_427 :
    m8b_13b_evBoxOk 4 ⟨1207, 1239, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_428 :
    m8b_13b_evBoxOk 4 ⟨1239, 1271, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_429 :
    m8b_13b_evBoxOk 4 ⟨1271, 1303, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_430 :
    m8b_13b_evBoxOk 4 ⟨1303, 1335, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_431 :
    m8b_13b_evBoxOk 4 ⟨1335, 1367, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_432 :
    m8b_13b_evBoxOk 4 ⟨1367, 1399, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_433 :
    m8b_13b_evBoxOk 4 ⟨1399, 1431, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_434 :
    m8b_13b_evBoxOk 4 ⟨1431, 1463, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_435 :
    m8b_13b_evBoxOk 4 ⟨1463, 1495, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_436 :
    m8b_13b_evBoxOk 4 ⟨1495, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8b_13b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13b_m11 m8b_13b_m12 m8b_13b_m22
      m8b_13b_m11Col m8b_13b_m12Col m8b_13b_m22Col
      m8b_13b_hsI m8b_13b_hσI m8b_13b_heI
      4 48 1
      392 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13b_m11 m8b_13b_m12 m8b_13b_m22
      m8b_13b_m11Col m8b_13b_m12Col m8b_13b_m22Col
      m8b_13b_hsI m8b_13b_hσI m8b_13b_heI
      4 48 1
      5 1 (m8b_13b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_59 <|
  hr
private theorem m8b_13b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13b_m11 m8b_13b_m12 m8b_13b_m22
      m8b_13b_m11Col m8b_13b_m12Col m8b_13b_m22Col
      m8b_13b_hsI m8b_13b_hσI m8b_13b_heI
      4 48 1
      452 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13b_m11 m8b_13b_m12 m8b_13b_m22
      m8b_13b_m11Col m8b_13b_m12Col m8b_13b_m22Col
      m8b_13b_hsI m8b_13b_hσI m8b_13b_heI
      4 48 1
      392 64 (m8b_13b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_119 <|
  hr
private theorem m8b_13b_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13b_m11 m8b_13b_m12 m8b_13b_m22
      m8b_13b_m11Col m8b_13b_m12Col m8b_13b_m22Col
      m8b_13b_hsI m8b_13b_hσI m8b_13b_heI
      4 48 1
      512 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13b_m11 m8b_13b_m12 m8b_13b_m22
      m8b_13b_m11Col m8b_13b_m12Col m8b_13b_m22Col
      m8b_13b_hsI m8b_13b_hσI m8b_13b_heI
      4 48 1
      452 64 (m8b_13b_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_179 <|
  hr
private theorem m8b_13b_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13b_m11 m8b_13b_m12 m8b_13b_m22
      m8b_13b_m11Col m8b_13b_m12Col m8b_13b_m22Col
      m8b_13b_hsI m8b_13b_hσI m8b_13b_heI
      4 48 1
      572 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13b_m11 m8b_13b_m12 m8b_13b_m22
      m8b_13b_m11Col m8b_13b_m12Col m8b_13b_m22Col
      m8b_13b_hsI m8b_13b_hσI m8b_13b_heI
      4 48 1
      512 64 (m8b_13b_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_239 <|
  hr
private theorem m8b_13b_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13b_m11 m8b_13b_m12 m8b_13b_m22
      m8b_13b_m11Col m8b_13b_m12Col m8b_13b_m22Col
      m8b_13b_hsI m8b_13b_hσI m8b_13b_heI
      4 48 1
      632 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13b_m11 m8b_13b_m12 m8b_13b_m22
      m8b_13b_m11Col m8b_13b_m12Col m8b_13b_m22Col
      m8b_13b_hsI m8b_13b_hσI m8b_13b_heI
      4 48 1
      572 64 (m8b_13b_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_299 <|
  hr
private theorem m8b_13b_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13b_m11 m8b_13b_m12 m8b_13b_m22
      m8b_13b_m11Col m8b_13b_m12Col m8b_13b_m22Col
      m8b_13b_hsI m8b_13b_hσI m8b_13b_heI
      4 48 1
      407 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13b_m11 m8b_13b_m12 m8b_13b_m22
      m8b_13b_m11Col m8b_13b_m12Col m8b_13b_m22Col
      m8b_13b_hsI m8b_13b_hσI m8b_13b_heI
      4 48 1
      632 64 (m8b_13b_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_359 <|
  hr
private theorem m8b_13b_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13b_m11 m8b_13b_m12 m8b_13b_m22
      m8b_13b_m11Col m8b_13b_m12Col m8b_13b_m22Col
      m8b_13b_hsI m8b_13b_hσI m8b_13b_heI
      4 48 1
      983 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13b_m11 m8b_13b_m12 m8b_13b_m22
      m8b_13b_m11Col m8b_13b_m12Col m8b_13b_m22Col
      m8b_13b_hsI m8b_13b_hσI m8b_13b_heI
      4 48 1
      407 32 (m8b_13b_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_419 <|
  hr
private theorem m8b_13b_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13b_m11 m8b_13b_m12 m8b_13b_m22
      m8b_13b_m11Col m8b_13b_m12Col m8b_13b_m22Col
      m8b_13b_hsI m8b_13b_hσI m8b_13b_heI
      4 48 1
      983 32 m8b_13b_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_13b_ev4_436 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8b_13b_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13b_m11 m8b_13b_m12 m8b_13b_m22
      m8b_13b_m11Col m8b_13b_m12Col m8b_13b_m22Col
      m8b_13b_hsI m8b_13b_hσI m8b_13b_heI
      4 48 1
      5 1 m8b_13b_ev4_boxes = true :=
  m8b_13b_ev4_ok_s0 <|
  m8b_13b_ev4_ok_s1 <|
  m8b_13b_ev4_ok_s2 <|
  m8b_13b_ev4_ok_s3 <|
  m8b_13b_ev4_ok_s4 <|
  m8b_13b_ev4_ok_s5 <|
  m8b_13b_ev4_ok_s6 <|
  m8b_13b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
