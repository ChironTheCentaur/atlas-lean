/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB408baCore

/-!
# Mixed Even Chunk 2 for `[0.517,0.5177]x[1.3625,1.365]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b4_08ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_08ba_ev4_0 :
    b4_08ba_evBoxOk 4 ⟨320, 321, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_1 :
    b4_08ba_evBoxOk 4 ⟨321, 322, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_2 :
    b4_08ba_evBoxOk 4 ⟨161, 162, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_3 :
    b4_08ba_evBoxOk 4 ⟨162, 163, 32, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_4 :
    b4_08ba_evBoxOk 4 ⟨326, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_5 :
    b4_08ba_evBoxOk 4 ⟨327, 328, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_6 :
    b4_08ba_evBoxOk 4 ⟨328, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_7 :
    b4_08ba_evBoxOk 4 ⟨329, 330, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_8 :
    b4_08ba_evBoxOk 4 ⟨330, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_9 :
    b4_08ba_evBoxOk 4 ⟨331, 332, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_10 :
    b4_08ba_evBoxOk 4 ⟨332, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_11 :
    b4_08ba_evBoxOk 4 ⟨333, 334, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_12 :
    b4_08ba_evBoxOk 4 ⟨334, 335, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_13 :
    b4_08ba_evBoxOk 4 ⟨670, 671, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_14 :
    b4_08ba_evBoxOk 4 ⟨671, 672, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_15 :
    b4_08ba_evBoxOk 4 ⟨672, 673, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_16 :
    b4_08ba_evBoxOk 4 ⟨673, 674, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_17 :
    b4_08ba_evBoxOk 4 ⟨674, 675, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_18 :
    b4_08ba_evBoxOk 4 ⟨675, 676, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_19 :
    b4_08ba_evBoxOk 4 ⟨676, 677, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_20 :
    b4_08ba_evBoxOk 4 ⟨677, 678, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_21 :
    b4_08ba_evBoxOk 4 ⟨678, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_22 :
    b4_08ba_evBoxOk 4 ⟨679, 680, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_23 :
    b4_08ba_evBoxOk 4 ⟨340, 341, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_24 :
    b4_08ba_evBoxOk 4 ⟨341, 342, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_25 :
    b4_08ba_evBoxOk 4 ⟨342, 343, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_26 :
    b4_08ba_evBoxOk 4 ⟨343, 344, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_27 :
    b4_08ba_evBoxOk 4 ⟨344, 345, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_28 :
    b4_08ba_evBoxOk 4 ⟨345, 346, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_29 :
    b4_08ba_evBoxOk 4 ⟨346, 347, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_30 :
    b4_08ba_evBoxOk 4 ⟨347, 348, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_31 :
    b4_08ba_evBoxOk 4 ⟨348, 349, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_32 :
    b4_08ba_evBoxOk 4 ⟨349, 350, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_33 :
    b4_08ba_evBoxOk 4 ⟨350, 351, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_34 :
    b4_08ba_evBoxOk 4 ⟨351, 353, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_35 :
    b4_08ba_evBoxOk 4 ⟨353, 355, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_36 :
    b4_08ba_evBoxOk 4 ⟨355, 357, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_37 :
    b4_08ba_evBoxOk 4 ⟨357, 359, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_38 :
    b4_08ba_evBoxOk 4 ⟨359, 361, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_39 :
    b4_08ba_evBoxOk 4 ⟨361, 363, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_40 :
    b4_08ba_evBoxOk 4 ⟨363, 365, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_41 :
    b4_08ba_evBoxOk 4 ⟨365, 367, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_42 :
    b4_08ba_evBoxOk 4 ⟨367, 369, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_43 :
    b4_08ba_evBoxOk 4 ⟨369, 371, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_44 :
    b4_08ba_evBoxOk 4 ⟨371, 373, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_45 :
    b4_08ba_evBoxOk 4 ⟨373, 375, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_46 :
    b4_08ba_evBoxOk 4 ⟨375, 377, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_47 :
    b4_08ba_evBoxOk 4 ⟨377, 379, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_48 :
    b4_08ba_evBoxOk 4 ⟨379, 381, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_49 :
    b4_08ba_evBoxOk 4 ⟨381, 383, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_50 :
    b4_08ba_evBoxOk 4 ⟨383, 385, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_51 :
    b4_08ba_evBoxOk 4 ⟨385, 387, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_52 :
    b4_08ba_evBoxOk 4 ⟨387, 389, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_53 :
    b4_08ba_evBoxOk 4 ⟨389, 391, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_54 :
    b4_08ba_evBoxOk 4 ⟨391, 393, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_55 :
    b4_08ba_evBoxOk 4 ⟨393, 395, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_56 :
    b4_08ba_evBoxOk 4 ⟨395, 397, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_57 :
    b4_08ba_evBoxOk 4 ⟨397, 399, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_58 :
    b4_08ba_evBoxOk 4 ⟨399, 401, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_59 :
    b4_08ba_evBoxOk 4 ⟨401, 403, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_60 :
    b4_08ba_evBoxOk 4 ⟨403, 404, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_61 :
    b4_08ba_evBoxOk 4 ⟨404, 405, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_62 :
    b4_08ba_evBoxOk 4 ⟨405, 406, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_63 :
    b4_08ba_evBoxOk 4 ⟨406, 407, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_64 :
    b4_08ba_evBoxOk 4 ⟨407, 408, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_65 :
    b4_08ba_evBoxOk 4 ⟨408, 409, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_66 :
    b4_08ba_evBoxOk 4 ⟨409, 410, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_67 :
    b4_08ba_evBoxOk 4 ⟨410, 411, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_68 :
    b4_08ba_evBoxOk 4 ⟨411, 412, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_69 :
    b4_08ba_evBoxOk 4 ⟨412, 413, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_70 :
    b4_08ba_evBoxOk 4 ⟨413, 414, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_71 :
    b4_08ba_evBoxOk 4 ⟨414, 415, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_72 :
    b4_08ba_evBoxOk 4 ⟨415, 416, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_73 :
    b4_08ba_evBoxOk 4 ⟨416, 417, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_74 :
    b4_08ba_evBoxOk 4 ⟨417, 418, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_75 :
    b4_08ba_evBoxOk 4 ⟨418, 419, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_76 :
    b4_08ba_evBoxOk 4 ⟨419, 420, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_77 :
    b4_08ba_evBoxOk 4 ⟨420, 421, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_78 :
    b4_08ba_evBoxOk 4 ⟨421, 422, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_79 :
    b4_08ba_evBoxOk 4 ⟨422, 423, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_80 :
    b4_08ba_evBoxOk 4 ⟨423, 424, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_81 :
    b4_08ba_evBoxOk 4 ⟨424, 425, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_82 :
    b4_08ba_evBoxOk 4 ⟨425, 426, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_83 :
    b4_08ba_evBoxOk 4 ⟨426, 427, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_84 :
    b4_08ba_evBoxOk 4 ⟨427, 428, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_85 :
    b4_08ba_evBoxOk 4 ⟨428, 429, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_86 :
    b4_08ba_evBoxOk 4 ⟨429, 430, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_87 :
    b4_08ba_evBoxOk 4 ⟨430, 431, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_88 :
    b4_08ba_evBoxOk 4 ⟨431, 432, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_89 :
    b4_08ba_evBoxOk 4 ⟨432, 433, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_90 :
    b4_08ba_evBoxOk 4 ⟨433, 434, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_91 :
    b4_08ba_evBoxOk 4 ⟨434, 435, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_92 :
    b4_08ba_evBoxOk 4 ⟨435, 436, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_93 :
    b4_08ba_evBoxOk 4 ⟨436, 437, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_94 :
    b4_08ba_evBoxOk 4 ⟨437, 438, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_95 :
    b4_08ba_evBoxOk 4 ⟨438, 439, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_96 :
    b4_08ba_evBoxOk 4 ⟨439, 440, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_97 :
    b4_08ba_evBoxOk 4 ⟨440, 441, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_98 :
    b4_08ba_evBoxOk 4 ⟨441, 442, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_99 :
    b4_08ba_evBoxOk 4 ⟨442, 443, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_100 :
    b4_08ba_evBoxOk 4 ⟨443, 444, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_101 :
    b4_08ba_evBoxOk 4 ⟨444, 445, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_102 :
    b4_08ba_evBoxOk 4 ⟨445, 446, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_103 :
    b4_08ba_evBoxOk 4 ⟨446, 447, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_104 :
    b4_08ba_evBoxOk 4 ⟨447, 448, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_105 :
    b4_08ba_evBoxOk 4 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_106 :
    b4_08ba_evBoxOk 4 ⟨449, 450, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_107 :
    b4_08ba_evBoxOk 4 ⟨450, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_108 :
    b4_08ba_evBoxOk 4 ⟨451, 452, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_109 :
    b4_08ba_evBoxOk 4 ⟨452, 453, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_110 :
    b4_08ba_evBoxOk 4 ⟨453, 454, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_111 :
    b4_08ba_evBoxOk 4 ⟨454, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_112 :
    b4_08ba_evBoxOk 4 ⟨455, 456, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_113 :
    b4_08ba_evBoxOk 4 ⟨456, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_114 :
    b4_08ba_evBoxOk 4 ⟨457, 458, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_115 :
    b4_08ba_evBoxOk 4 ⟨458, 459, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_116 :
    b4_08ba_evBoxOk 4 ⟨459, 460, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_117 :
    b4_08ba_evBoxOk 4 ⟨460, 461, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_118 :
    b4_08ba_evBoxOk 4 ⟨461, 462, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_119 :
    b4_08ba_evBoxOk 4 ⟨462, 463, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_120 :
    b4_08ba_evBoxOk 4 ⟨463, 464, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_121 :
    b4_08ba_evBoxOk 4 ⟨464, 465, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_122 :
    b4_08ba_evBoxOk 4 ⟨465, 466, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_123 :
    b4_08ba_evBoxOk 4 ⟨466, 467, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_124 :
    b4_08ba_evBoxOk 4 ⟨467, 468, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_125 :
    b4_08ba_evBoxOk 4 ⟨468, 469, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_126 :
    b4_08ba_evBoxOk 4 ⟨469, 470, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_127 :
    b4_08ba_evBoxOk 4 ⟨470, 471, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_128 :
    b4_08ba_evBoxOk 4 ⟨471, 472, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_129 :
    b4_08ba_evBoxOk 4 ⟨472, 473, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_130 :
    b4_08ba_evBoxOk 4 ⟨473, 474, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_131 :
    b4_08ba_evBoxOk 4 ⟨474, 475, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_132 :
    b4_08ba_evBoxOk 4 ⟨475, 476, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_133 :
    b4_08ba_evBoxOk 4 ⟨476, 477, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_134 :
    b4_08ba_evBoxOk 4 ⟨477, 478, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_135 :
    b4_08ba_evBoxOk 4 ⟨478, 479, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_136 :
    b4_08ba_evBoxOk 4 ⟨479, 480, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_137 :
    b4_08ba_evBoxOk 4 ⟨480, 481, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_138 :
    b4_08ba_evBoxOk 4 ⟨481, 482, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_139 :
    b4_08ba_evBoxOk 4 ⟨482, 483, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_140 :
    b4_08ba_evBoxOk 4 ⟨483, 484, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_141 :
    b4_08ba_evBoxOk 4 ⟨484, 485, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_142 :
    b4_08ba_evBoxOk 4 ⟨485, 486, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_143 :
    b4_08ba_evBoxOk 4 ⟨486, 487, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_144 :
    b4_08ba_evBoxOk 4 ⟨487, 488, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_145 :
    b4_08ba_evBoxOk 4 ⟨488, 489, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_146 :
    b4_08ba_evBoxOk 4 ⟨489, 490, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_147 :
    b4_08ba_evBoxOk 4 ⟨490, 491, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_148 :
    b4_08ba_evBoxOk 4 ⟨491, 492, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_149 :
    b4_08ba_evBoxOk 4 ⟨492, 493, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_150 :
    b4_08ba_evBoxOk 4 ⟨493, 494, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_151 :
    b4_08ba_evBoxOk 4 ⟨494, 495, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_152 :
    b4_08ba_evBoxOk 4 ⟨495, 496, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_153 :
    b4_08ba_evBoxOk 4 ⟨496, 497, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_154 :
    b4_08ba_evBoxOk 4 ⟨497, 498, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_155 :
    b4_08ba_evBoxOk 4 ⟨498, 499, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_156 :
    b4_08ba_evBoxOk 4 ⟨499, 500, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_157 :
    b4_08ba_evBoxOk 4 ⟨500, 501, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_158 :
    b4_08ba_evBoxOk 4 ⟨501, 502, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_159 :
    b4_08ba_evBoxOk 4 ⟨502, 503, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_160 :
    b4_08ba_evBoxOk 4 ⟨503, 504, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_161 :
    b4_08ba_evBoxOk 4 ⟨504, 505, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_162 :
    b4_08ba_evBoxOk 4 ⟨505, 506, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_163 :
    b4_08ba_evBoxOk 4 ⟨506, 507, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_164 :
    b4_08ba_evBoxOk 4 ⟨507, 508, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_165 :
    b4_08ba_evBoxOk 4 ⟨508, 509, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_166 :
    b4_08ba_evBoxOk 4 ⟨509, 510, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_167 :
    b4_08ba_evBoxOk 4 ⟨510, 511, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_168 :
    b4_08ba_evBoxOk 4 ⟨511, 512, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_169 :
    b4_08ba_evBoxOk 4 ⟨512, 513, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_170 :
    b4_08ba_evBoxOk 4 ⟨513, 514, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_171 :
    b4_08ba_evBoxOk 4 ⟨514, 515, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_172 :
    b4_08ba_evBoxOk 4 ⟨515, 516, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_173 :
    b4_08ba_evBoxOk 4 ⟨516, 517, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_174 :
    b4_08ba_evBoxOk 4 ⟨517, 518, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_175 :
    b4_08ba_evBoxOk 4 ⟨518, 519, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_176 :
    b4_08ba_evBoxOk 4 ⟨519, 520, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_177 :
    b4_08ba_evBoxOk 4 ⟨520, 521, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_178 :
    b4_08ba_evBoxOk 4 ⟨521, 522, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_179 :
    b4_08ba_evBoxOk 4 ⟨522, 523, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_180 :
    b4_08ba_evBoxOk 4 ⟨523, 524, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_181 :
    b4_08ba_evBoxOk 4 ⟨524, 525, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_182 :
    b4_08ba_evBoxOk 4 ⟨525, 526, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_183 :
    b4_08ba_evBoxOk 4 ⟨526, 527, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_184 :
    b4_08ba_evBoxOk 4 ⟨527, 528, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_185 :
    b4_08ba_evBoxOk 4 ⟨528, 529, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_186 :
    b4_08ba_evBoxOk 4 ⟨529, 530, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_187 :
    b4_08ba_evBoxOk 4 ⟨530, 531, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_188 :
    b4_08ba_evBoxOk 4 ⟨531, 532, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_189 :
    b4_08ba_evBoxOk 4 ⟨532, 533, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_190 :
    b4_08ba_evBoxOk 4 ⟨533, 534, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_191 :
    b4_08ba_evBoxOk 4 ⟨534, 535, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_192 :
    b4_08ba_evBoxOk 4 ⟨535, 536, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_193 :
    b4_08ba_evBoxOk 4 ⟨536, 537, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_194 :
    b4_08ba_evBoxOk 4 ⟨537, 538, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_195 :
    b4_08ba_evBoxOk 4 ⟨538, 539, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_196 :
    b4_08ba_evBoxOk 4 ⟨539, 540, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_197 :
    b4_08ba_evBoxOk 4 ⟨540, 541, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_198 :
    b4_08ba_evBoxOk 4 ⟨541, 542, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_199 :
    b4_08ba_evBoxOk 4 ⟨542, 543, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_200 :
    b4_08ba_evBoxOk 4 ⟨543, 544, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_201 :
    b4_08ba_evBoxOk 4 ⟨544, 545, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_202 :
    b4_08ba_evBoxOk 4 ⟨545, 546, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_203 :
    b4_08ba_evBoxOk 4 ⟨546, 547, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_204 :
    b4_08ba_evBoxOk 4 ⟨547, 548, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_205 :
    b4_08ba_evBoxOk 4 ⟨548, 549, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_206 :
    b4_08ba_evBoxOk 4 ⟨549, 550, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_207 :
    b4_08ba_evBoxOk 4 ⟨550, 551, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_208 :
    b4_08ba_evBoxOk 4 ⟨551, 552, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_209 :
    b4_08ba_evBoxOk 4 ⟨552, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_210 :
    b4_08ba_evBoxOk 4 ⟨553, 554, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_211 :
    b4_08ba_evBoxOk 4 ⟨554, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_212 :
    b4_08ba_evBoxOk 4 ⟨555, 556, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_213 :
    b4_08ba_evBoxOk 4 ⟨556, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_214 :
    b4_08ba_evBoxOk 4 ⟨557, 558, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_215 :
    b4_08ba_evBoxOk 4 ⟨558, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_216 :
    b4_08ba_evBoxOk 4 ⟨559, 560, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_217 :
    b4_08ba_evBoxOk 4 ⟨560, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_218 :
    b4_08ba_evBoxOk 4 ⟨561, 562, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_219 :
    b4_08ba_evBoxOk 4 ⟨562, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_220 :
    b4_08ba_evBoxOk 4 ⟨563, 564, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_221 :
    b4_08ba_evBoxOk 4 ⟨564, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_222 :
    b4_08ba_evBoxOk 4 ⟨565, 566, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_223 :
    b4_08ba_evBoxOk 4 ⟨566, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_224 :
    b4_08ba_evBoxOk 4 ⟨567, 568, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_225 :
    b4_08ba_evBoxOk 4 ⟨568, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_226 :
    b4_08ba_evBoxOk 4 ⟨569, 570, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_227 :
    b4_08ba_evBoxOk 4 ⟨570, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_228 :
    b4_08ba_evBoxOk 4 ⟨571, 572, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_229 :
    b4_08ba_evBoxOk 4 ⟨572, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_230 :
    b4_08ba_evBoxOk 4 ⟨573, 574, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_231 :
    b4_08ba_evBoxOk 4 ⟨574, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_232 :
    b4_08ba_evBoxOk 4 ⟨575, 576, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_233 :
    b4_08ba_evBoxOk 4 ⟨576, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_234 :
    b4_08ba_evBoxOk 4 ⟨577, 578, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_235 :
    b4_08ba_evBoxOk 4 ⟨578, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_236 :
    b4_08ba_evBoxOk 4 ⟨579, 580, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_237 :
    b4_08ba_evBoxOk 4 ⟨580, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_238 :
    b4_08ba_evBoxOk 4 ⟨581, 582, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_239 :
    b4_08ba_evBoxOk 4 ⟨582, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_240 :
    b4_08ba_evBoxOk 4 ⟨583, 584, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_241 :
    b4_08ba_evBoxOk 4 ⟨584, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_242 :
    b4_08ba_evBoxOk 4 ⟨585, 586, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_243 :
    b4_08ba_evBoxOk 4 ⟨586, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_244 :
    b4_08ba_evBoxOk 4 ⟨587, 588, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_245 :
    b4_08ba_evBoxOk 4 ⟨588, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_246 :
    b4_08ba_evBoxOk 4 ⟨589, 590, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_247 :
    b4_08ba_evBoxOk 4 ⟨590, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_248 :
    b4_08ba_evBoxOk 4 ⟨591, 592, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_249 :
    b4_08ba_evBoxOk 4 ⟨592, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_250 :
    b4_08ba_evBoxOk 4 ⟨593, 594, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_251 :
    b4_08ba_evBoxOk 4 ⟨594, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_252 :
    b4_08ba_evBoxOk 4 ⟨595, 596, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_253 :
    b4_08ba_evBoxOk 4 ⟨596, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_254 :
    b4_08ba_evBoxOk 4 ⟨597, 598, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_255 :
    b4_08ba_evBoxOk 4 ⟨598, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_256 :
    b4_08ba_evBoxOk 4 ⟨599, 600, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_257 :
    b4_08ba_evBoxOk 4 ⟨600, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_258 :
    b4_08ba_evBoxOk 4 ⟨601, 602, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_259 :
    b4_08ba_evBoxOk 4 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_260 :
    b4_08ba_evBoxOk 4 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_261 :
    b4_08ba_evBoxOk 4 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_262 :
    b4_08ba_evBoxOk 4 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_263 :
    b4_08ba_evBoxOk 4 ⟨606, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_264 :
    b4_08ba_evBoxOk 4 ⟨607, 608, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_265 :
    b4_08ba_evBoxOk 4 ⟨608, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_266 :
    b4_08ba_evBoxOk 4 ⟨609, 610, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_267 :
    b4_08ba_evBoxOk 4 ⟨610, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_268 :
    b4_08ba_evBoxOk 4 ⟨611, 612, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_269 :
    b4_08ba_evBoxOk 4 ⟨612, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_270 :
    b4_08ba_evBoxOk 4 ⟨613, 614, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_271 :
    b4_08ba_evBoxOk 4 ⟨614, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_272 :
    b4_08ba_evBoxOk 4 ⟨615, 616, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_273 :
    b4_08ba_evBoxOk 4 ⟨616, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_274 :
    b4_08ba_evBoxOk 4 ⟨617, 618, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_275 :
    b4_08ba_evBoxOk 4 ⟨618, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_276 :
    b4_08ba_evBoxOk 4 ⟨619, 620, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_277 :
    b4_08ba_evBoxOk 4 ⟨620, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_278 :
    b4_08ba_evBoxOk 4 ⟨621, 622, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_279 :
    b4_08ba_evBoxOk 4 ⟨622, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_280 :
    b4_08ba_evBoxOk 4 ⟨623, 624, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_281 :
    b4_08ba_evBoxOk 4 ⟨624, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_282 :
    b4_08ba_evBoxOk 4 ⟨625, 626, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_283 :
    b4_08ba_evBoxOk 4 ⟨626, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_284 :
    b4_08ba_evBoxOk 4 ⟨627, 628, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_285 :
    b4_08ba_evBoxOk 4 ⟨628, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_286 :
    b4_08ba_evBoxOk 4 ⟨629, 630, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_287 :
    b4_08ba_evBoxOk 4 ⟨630, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_288 :
    b4_08ba_evBoxOk 4 ⟨631, 632, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_289 :
    b4_08ba_evBoxOk 4 ⟨316, 317, 32, 20, 7, 2⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_290 :
    b4_08ba_evBoxOk 4 ⟨317, 318, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_291 :
    b4_08ba_evBoxOk 4 ⟨318, 319, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_292 :
    b4_08ba_evBoxOk 4 ⟨319, 320, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_293 :
    b4_08ba_evBoxOk 4 ⟨320, 321, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_294 :
    b4_08ba_evBoxOk 4 ⟨321, 322, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_295 :
    b4_08ba_evBoxOk 4 ⟨322, 323, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_296 :
    b4_08ba_evBoxOk 4 ⟨323, 324, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_297 :
    b4_08ba_evBoxOk 4 ⟨324, 325, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_298 :
    b4_08ba_evBoxOk 4 ⟨325, 326, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_299 :
    b4_08ba_evBoxOk 4 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_300 :
    b4_08ba_evBoxOk 4 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_301 :
    b4_08ba_evBoxOk 4 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_302 :
    b4_08ba_evBoxOk 4 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_303 :
    b4_08ba_evBoxOk 4 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_304 :
    b4_08ba_evBoxOk 4 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_305 :
    b4_08ba_evBoxOk 4 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_306 :
    b4_08ba_evBoxOk 4 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_307 :
    b4_08ba_evBoxOk 4 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_308 :
    b4_08ba_evBoxOk 4 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_309 :
    b4_08ba_evBoxOk 4 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_310 :
    b4_08ba_evBoxOk 4 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_311 :
    b4_08ba_evBoxOk 4 ⟨338, 339, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_312 :
    b4_08ba_evBoxOk 4 ⟨339, 340, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_313 :
    b4_08ba_evBoxOk 4 ⟨340, 341, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_314 :
    b4_08ba_evBoxOk 4 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_315 :
    b4_08ba_evBoxOk 4 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_316 :
    b4_08ba_evBoxOk 4 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_317 :
    b4_08ba_evBoxOk 4 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_318 :
    b4_08ba_evBoxOk 4 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_319 :
    b4_08ba_evBoxOk 4 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_320 :
    b4_08ba_evBoxOk 4 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_321 :
    b4_08ba_evBoxOk 4 ⟨348, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_322 :
    b4_08ba_evBoxOk 4 ⟨349, 350, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_323 :
    b4_08ba_evBoxOk 4 ⟨350, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_324 :
    b4_08ba_evBoxOk 4 ⟨351, 352, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_325 :
    b4_08ba_evBoxOk 4 ⟨176, 177, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_326 :
    b4_08ba_evBoxOk 4 ⟨177, 178, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_327 :
    b4_08ba_evBoxOk 4 ⟨178, 179, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_328 :
    b4_08ba_evBoxOk 4 ⟨179, 180, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_329 :
    b4_08ba_evBoxOk 4 ⟨180, 181, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_330 :
    b4_08ba_evBoxOk 4 ⟨181, 182, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_331 :
    b4_08ba_evBoxOk 4 ⟨182, 183, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_332 :
    b4_08ba_evBoxOk 4 ⟨183, 184, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_333 :
    b4_08ba_evBoxOk 4 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_334 :
    b4_08ba_evBoxOk 4 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_335 :
    b4_08ba_evBoxOk 4 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_336 :
    b4_08ba_evBoxOk 4 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_337 :
    b4_08ba_evBoxOk 4 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_338 :
    b4_08ba_evBoxOk 4 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_339 :
    b4_08ba_evBoxOk 4 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_340 :
    b4_08ba_evBoxOk 4 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_341 :
    b4_08ba_evBoxOk 4 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_342 :
    b4_08ba_evBoxOk 4 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_343 :
    b4_08ba_evBoxOk 4 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_344 :
    b4_08ba_evBoxOk 4 ⟨195, 196, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_345 :
    b4_08ba_evBoxOk 4 ⟨196, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_346 :
    b4_08ba_evBoxOk 4 ⟨197, 198, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_347 :
    b4_08ba_evBoxOk 4 ⟨198, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_348 :
    b4_08ba_evBoxOk 4 ⟨199, 200, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_349 :
    b4_08ba_evBoxOk 4 ⟨100, 101, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_350 :
    b4_08ba_evBoxOk 4 ⟨101, 102, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_351 :
    b4_08ba_evBoxOk 4 ⟨102, 103, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_352 :
    b4_08ba_evBoxOk 4 ⟨103, 104, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_353 :
    b4_08ba_evBoxOk 4 ⟨104, 105, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_354 :
    b4_08ba_evBoxOk 4 ⟨105, 106, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_355 :
    b4_08ba_evBoxOk 4 ⟨106, 107, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_356 :
    b4_08ba_evBoxOk 4 ⟨107, 108, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_357 :
    b4_08ba_evBoxOk 4 ⟨108, 109, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_358 :
    b4_08ba_evBoxOk 4 ⟨109, 110, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_359 :
    b4_08ba_evBoxOk 4 ⟨110, 111, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_360 :
    b4_08ba_evBoxOk 4 ⟨111, 112, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_361 :
    b4_08ba_evBoxOk 4 ⟨112, 113, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_362 :
    b4_08ba_evBoxOk 4 ⟨113, 114, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_363 :
    b4_08ba_evBoxOk 4 ⟨114, 115, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_364 :
    b4_08ba_evBoxOk 4 ⟨115, 116, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_365 :
    b4_08ba_evBoxOk 4 ⟨116, 117, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_366 :
    b4_08ba_evBoxOk 4 ⟨117, 118, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_367 :
    b4_08ba_evBoxOk 4 ⟨118, 119, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_368 :
    b4_08ba_evBoxOk 4 ⟨119, 120, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_369 :
    b4_08ba_evBoxOk 4 ⟨120, 121, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_370 :
    b4_08ba_evBoxOk 4 ⟨121, 122, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_371 :
    b4_08ba_evBoxOk 4 ⟨61, 62, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_372 :
    b4_08ba_evBoxOk 4 ⟨62, 63, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_373 :
    b4_08ba_evBoxOk 4 ⟨63, 64, 4, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_374 :
    b4_08ba_evBoxOk 4 ⟨64, 65, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_375 :
    b4_08ba_evBoxOk 4 ⟨65, 66, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_376 :
    b4_08ba_evBoxOk 4 ⟨66, 67, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_377 :
    b4_08ba_evBoxOk 4 ⟨67, 68, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_378 :
    b4_08ba_evBoxOk 4 ⟨68, 69, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_379 :
    b4_08ba_evBoxOk 4 ⟨69, 70, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_380 :
    b4_08ba_evBoxOk 4 ⟨70, 71, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_381 :
    b4_08ba_evBoxOk 4 ⟨71, 72, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_382 :
    b4_08ba_evBoxOk 4 ⟨72, 73, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_383 :
    b4_08ba_evBoxOk 4 ⟨73, 74, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_384 :
    b4_08ba_evBoxOk 4 ⟨74, 75, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_385 :
    b4_08ba_evBoxOk 4 ⟨75, 76, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_386 :
    b4_08ba_evBoxOk 4 ⟨76, 77, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_387 :
    b4_08ba_evBoxOk 4 ⟨77, 78, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_388 :
    b4_08ba_evBoxOk 4 ⟨78, 79, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_389 :
    b4_08ba_evBoxOk 4 ⟨79, 80, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_390 :
    b4_08ba_evBoxOk 4 ⟨80, 81, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_391 :
    b4_08ba_evBoxOk 4 ⟨81, 82, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_392 :
    b4_08ba_evBoxOk 4 ⟨41, 42, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_393 :
    b4_08ba_evBoxOk 4 ⟨42, 43, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_394 :
    b4_08ba_evBoxOk 4 ⟨43, 44, 2, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_395 :
    b4_08ba_evBoxOk 4 ⟨44, 45, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_396 :
    b4_08ba_evBoxOk 4 ⟨45, 46, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_397 :
    b4_08ba_evBoxOk 4 ⟨46, 47, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_398 :
    b4_08ba_evBoxOk 4 ⟨47, 48, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_399 :
    b4_08ba_evBoxOk 4 ⟨48, 49, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_400 :
    b4_08ba_evBoxOk 4 ⟨49, 50, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_401 :
    b4_08ba_evBoxOk 4 ⟨50, 51, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_402 :
    b4_08ba_evBoxOk 4 ⟨51, 52, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_403 :
    b4_08ba_evBoxOk 4 ⟨52, 53, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_404 :
    b4_08ba_evBoxOk 4 ⟨53, 54, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_405 :
    b4_08ba_evBoxOk 4 ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_406 :
    b4_08ba_evBoxOk 4 ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_407 :
    b4_08ba_evBoxOk 4 ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_408 :
    b4_08ba_evBoxOk 4 ⟨57, 58, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_409 :
    b4_08ba_evBoxOk 4 ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_410 :
    b4_08ba_evBoxOk 4 ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_411 :
    b4_08ba_evBoxOk 4 ⟨60, 61, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_412 :
    b4_08ba_evBoxOk 4 ⟨61, 62, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_413 :
    b4_08ba_evBoxOk 4 ⟨31, 32, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_414 :
    b4_08ba_evBoxOk 4 ⟨32, 33, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_415 :
    b4_08ba_evBoxOk 4 ⟨33, 34, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_416 :
    b4_08ba_evBoxOk 4 ⟨34, 35, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_417 :
    b4_08ba_evBoxOk 4 ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_418 :
    b4_08ba_evBoxOk 4 ⟨36, 37, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_419 :
    b4_08ba_evBoxOk 4 ⟨37, 38, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_420 :
    b4_08ba_evBoxOk 4 ⟨38, 39, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_421 :
    b4_08ba_evBoxOk 4 ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_422 :
    b4_08ba_evBoxOk 4 ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_423 :
    b4_08ba_evBoxOk 4 ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_424 :
    b4_08ba_evBoxOk 4 ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_425 :
    b4_08ba_evBoxOk 4 ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_426 :
    b4_08ba_evBoxOk 4 ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_427 :
    b4_08ba_evBoxOk 4 ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_428 :
    b4_08ba_evBoxOk 4 ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_429 :
    b4_08ba_evBoxOk 4 ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_08ba_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08ba_m11 b4_08ba_m12 b4_08ba_m22
      b4_08ba_m11Col b4_08ba_m12Col b4_08ba_m22Col
      b4_08ba_hsI b4_08ba_hσI b4_08ba_heI
      4 48 1
      403 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08ba_m11 b4_08ba_m12 b4_08ba_m22
      b4_08ba_m11Col b4_08ba_m12Col b4_08ba_m22Col
      b4_08ba_hsI b4_08ba_hσI b4_08ba_heI
      4 48 1
      5 1 (b4_08ba_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_59 <|
  hr
private theorem b4_08ba_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08ba_m11 b4_08ba_m12 b4_08ba_m22
      b4_08ba_m11Col b4_08ba_m12Col b4_08ba_m22Col
      b4_08ba_hsI b4_08ba_hσI b4_08ba_heI
      4 48 1
      463 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08ba_m11 b4_08ba_m12 b4_08ba_m22
      b4_08ba_m11Col b4_08ba_m12Col b4_08ba_m22Col
      b4_08ba_hsI b4_08ba_hσI b4_08ba_heI
      4 48 1
      403 64 (b4_08ba_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_119 <|
  hr
private theorem b4_08ba_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08ba_m11 b4_08ba_m12 b4_08ba_m22
      b4_08ba_m11Col b4_08ba_m12Col b4_08ba_m22Col
      b4_08ba_hsI b4_08ba_hσI b4_08ba_heI
      4 48 1
      523 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08ba_m11 b4_08ba_m12 b4_08ba_m22
      b4_08ba_m11Col b4_08ba_m12Col b4_08ba_m22Col
      b4_08ba_hsI b4_08ba_hσI b4_08ba_heI
      4 48 1
      463 64 (b4_08ba_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_179 <|
  hr
private theorem b4_08ba_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08ba_m11 b4_08ba_m12 b4_08ba_m22
      b4_08ba_m11Col b4_08ba_m12Col b4_08ba_m22Col
      b4_08ba_hsI b4_08ba_hσI b4_08ba_heI
      4 48 1
      583 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08ba_m11 b4_08ba_m12 b4_08ba_m22
      b4_08ba_m11Col b4_08ba_m12Col b4_08ba_m22Col
      b4_08ba_hsI b4_08ba_hσI b4_08ba_heI
      4 48 1
      523 64 (b4_08ba_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_239 <|
  hr
private theorem b4_08ba_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08ba_m11 b4_08ba_m12 b4_08ba_m22
      b4_08ba_m11Col b4_08ba_m12Col b4_08ba_m22Col
      b4_08ba_hsI b4_08ba_hσI b4_08ba_heI
      4 48 1
      327 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08ba_m11 b4_08ba_m12 b4_08ba_m22
      b4_08ba_m11Col b4_08ba_m12Col b4_08ba_m22Col
      b4_08ba_hsI b4_08ba_hσI b4_08ba_heI
      4 48 1
      583 64 (b4_08ba_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_299 <|
  hr
private theorem b4_08ba_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08ba_m11 b4_08ba_m12 b4_08ba_m22
      b4_08ba_m11Col b4_08ba_m12Col b4_08ba_m22Col
      b4_08ba_hsI b4_08ba_hσI b4_08ba_heI
      4 48 1
      111 8 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08ba_m11 b4_08ba_m12 b4_08ba_m22
      b4_08ba_m11Col b4_08ba_m12Col b4_08ba_m22Col
      b4_08ba_hsI b4_08ba_hσI b4_08ba_heI
      4 48 1
      327 32 (b4_08ba_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_359 <|
  hr
private theorem b4_08ba_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08ba_m11 b4_08ba_m12 b4_08ba_m22
      b4_08ba_m11Col b4_08ba_m12Col b4_08ba_m22Col
      b4_08ba_hsI b4_08ba_hσI b4_08ba_heI
      4 48 1
      38 1 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08ba_m11 b4_08ba_m12 b4_08ba_m22
      b4_08ba_m11Col b4_08ba_m12Col b4_08ba_m22Col
      b4_08ba_hsI b4_08ba_hσI b4_08ba_heI
      4 48 1
      111 8 (b4_08ba_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_419 <|
  hr
private theorem b4_08ba_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08ba_m11 b4_08ba_m12 b4_08ba_m22
      b4_08ba_m11Col b4_08ba_m12Col b4_08ba_m22Col
      b4_08ba_hsI b4_08ba_hσI b4_08ba_heI
      4 48 1
      38 1 b4_08ba_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_08ba_ev4_429 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b4_08ba_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_08ba_m11 b4_08ba_m12 b4_08ba_m22
      b4_08ba_m11Col b4_08ba_m12Col b4_08ba_m22Col
      b4_08ba_hsI b4_08ba_hσI b4_08ba_heI
      4 48 1
      5 1 b4_08ba_ev4_boxes = true :=
  b4_08ba_ev4_ok_s0 <|
  b4_08ba_ev4_ok_s1 <|
  b4_08ba_ev4_ok_s2 <|
  b4_08ba_ev4_ok_s3 <|
  b4_08ba_ev4_ok_s4 <|
  b4_08ba_ev4_ok_s5 <|
  b4_08ba_ev4_ok_s6 <|
  b4_08ba_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
