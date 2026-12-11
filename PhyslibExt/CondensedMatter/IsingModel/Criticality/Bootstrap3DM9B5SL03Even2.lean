/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9B5SL03Core

/-!
# Mixed Even Chunk 2 for `[0.5165,0.51675]x[1.379609,1.380313]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m9b5sl_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9b5sl_03_ev4_0 :
    m9b5sl_03_evBoxOk 4 ⟨320, 321, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_1 :
    m9b5sl_03_evBoxOk 4 ⟨321, 323, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_2 :
    m9b5sl_03_evBoxOk 4 ⟨323, 325, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_3 :
    m9b5sl_03_evBoxOk 4 ⟨325, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_4 :
    m9b5sl_03_evBoxOk 4 ⟨327, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_5 :
    m9b5sl_03_evBoxOk 4 ⟨329, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_6 :
    m9b5sl_03_evBoxOk 4 ⟨331, 332, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_7 :
    m9b5sl_03_evBoxOk 4 ⟨332, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_8 :
    m9b5sl_03_evBoxOk 4 ⟨333, 334, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_9 :
    m9b5sl_03_evBoxOk 4 ⟨334, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_10 :
    m9b5sl_03_evBoxOk 4 ⟨335, 336, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_11 :
    m9b5sl_03_evBoxOk 4 ⟨336, 337, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_12 :
    m9b5sl_03_evBoxOk 4 ⟨337, 338, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_13 :
    m9b5sl_03_evBoxOk 4 ⟨338, 339, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_14 :
    m9b5sl_03_evBoxOk 4 ⟨678, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_15 :
    m9b5sl_03_evBoxOk 4 ⟨679, 680, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_16 :
    m9b5sl_03_evBoxOk 4 ⟨680, 681, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_17 :
    m9b5sl_03_evBoxOk 4 ⟨681, 682, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_18 :
    m9b5sl_03_evBoxOk 4 ⟨682, 683, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_19 :
    m9b5sl_03_evBoxOk 4 ⟨683, 684, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_20 :
    m9b5sl_03_evBoxOk 4 ⟨684, 685, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_21 :
    m9b5sl_03_evBoxOk 4 ⟨685, 686, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_22 :
    m9b5sl_03_evBoxOk 4 ⟨686, 687, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_23 :
    m9b5sl_03_evBoxOk 4 ⟨687, 688, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_24 :
    m9b5sl_03_evBoxOk 4 ⟨688, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_25 :
    m9b5sl_03_evBoxOk 4 ⟨689, 690, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_26 :
    m9b5sl_03_evBoxOk 4 ⟨690, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_27 :
    m9b5sl_03_evBoxOk 4 ⟨691, 692, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_28 :
    m9b5sl_03_evBoxOk 4 ⟨346, 347, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_29 :
    m9b5sl_03_evBoxOk 4 ⟨347, 348, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_30 :
    m9b5sl_03_evBoxOk 4 ⟨348, 349, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_31 :
    m9b5sl_03_evBoxOk 4 ⟨349, 350, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_32 :
    m9b5sl_03_evBoxOk 4 ⟨350, 351, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_33 :
    m9b5sl_03_evBoxOk 4 ⟨351, 352, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_34 :
    m9b5sl_03_evBoxOk 4 ⟨352, 353, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_35 :
    m9b5sl_03_evBoxOk 4 ⟨353, 354, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_36 :
    m9b5sl_03_evBoxOk 4 ⟨354, 355, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_37 :
    m9b5sl_03_evBoxOk 4 ⟨355, 356, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_38 :
    m9b5sl_03_evBoxOk 4 ⟨356, 357, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_39 :
    m9b5sl_03_evBoxOk 4 ⟨357, 359, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_40 :
    m9b5sl_03_evBoxOk 4 ⟨359, 361, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_41 :
    m9b5sl_03_evBoxOk 4 ⟨361, 363, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_42 :
    m9b5sl_03_evBoxOk 4 ⟨363, 365, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_43 :
    m9b5sl_03_evBoxOk 4 ⟨365, 367, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_44 :
    m9b5sl_03_evBoxOk 4 ⟨367, 369, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_45 :
    m9b5sl_03_evBoxOk 4 ⟨369, 371, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_46 :
    m9b5sl_03_evBoxOk 4 ⟨371, 373, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_47 :
    m9b5sl_03_evBoxOk 4 ⟨373, 375, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_48 :
    m9b5sl_03_evBoxOk 4 ⟨375, 377, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_49 :
    m9b5sl_03_evBoxOk 4 ⟨377, 379, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_50 :
    m9b5sl_03_evBoxOk 4 ⟨379, 381, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_51 :
    m9b5sl_03_evBoxOk 4 ⟨381, 383, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_52 :
    m9b5sl_03_evBoxOk 4 ⟨383, 385, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_53 :
    m9b5sl_03_evBoxOk 4 ⟨385, 387, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_54 :
    m9b5sl_03_evBoxOk 4 ⟨387, 389, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_55 :
    m9b5sl_03_evBoxOk 4 ⟨389, 391, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_56 :
    m9b5sl_03_evBoxOk 4 ⟨391, 393, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_57 :
    m9b5sl_03_evBoxOk 4 ⟨393, 395, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_58 :
    m9b5sl_03_evBoxOk 4 ⟨395, 397, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_59 :
    m9b5sl_03_evBoxOk 4 ⟨397, 399, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_60 :
    m9b5sl_03_evBoxOk 4 ⟨399, 401, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_61 :
    m9b5sl_03_evBoxOk 4 ⟨401, 403, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_62 :
    m9b5sl_03_evBoxOk 4 ⟨403, 405, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_63 :
    m9b5sl_03_evBoxOk 4 ⟨405, 407, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_64 :
    m9b5sl_03_evBoxOk 4 ⟨407, 409, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_65 :
    m9b5sl_03_evBoxOk 4 ⟨409, 411, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_66 :
    m9b5sl_03_evBoxOk 4 ⟨411, 413, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_67 :
    m9b5sl_03_evBoxOk 4 ⟨413, 415, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_68 :
    m9b5sl_03_evBoxOk 4 ⟨415, 417, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_69 :
    m9b5sl_03_evBoxOk 4 ⟨417, 419, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_70 :
    m9b5sl_03_evBoxOk 4 ⟨419, 420, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_71 :
    m9b5sl_03_evBoxOk 4 ⟨420, 421, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_72 :
    m9b5sl_03_evBoxOk 4 ⟨421, 422, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_73 :
    m9b5sl_03_evBoxOk 4 ⟨422, 423, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_74 :
    m9b5sl_03_evBoxOk 4 ⟨423, 424, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_75 :
    m9b5sl_03_evBoxOk 4 ⟨424, 425, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_76 :
    m9b5sl_03_evBoxOk 4 ⟨425, 426, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_77 :
    m9b5sl_03_evBoxOk 4 ⟨426, 427, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_78 :
    m9b5sl_03_evBoxOk 4 ⟨427, 428, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_79 :
    m9b5sl_03_evBoxOk 4 ⟨428, 429, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_80 :
    m9b5sl_03_evBoxOk 4 ⟨429, 430, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_81 :
    m9b5sl_03_evBoxOk 4 ⟨430, 431, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_82 :
    m9b5sl_03_evBoxOk 4 ⟨431, 432, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_83 :
    m9b5sl_03_evBoxOk 4 ⟨432, 433, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_84 :
    m9b5sl_03_evBoxOk 4 ⟨433, 434, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_85 :
    m9b5sl_03_evBoxOk 4 ⟨434, 435, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_86 :
    m9b5sl_03_evBoxOk 4 ⟨435, 436, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_87 :
    m9b5sl_03_evBoxOk 4 ⟨436, 437, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_88 :
    m9b5sl_03_evBoxOk 4 ⟨437, 438, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_89 :
    m9b5sl_03_evBoxOk 4 ⟨438, 439, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_90 :
    m9b5sl_03_evBoxOk 4 ⟨439, 440, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_91 :
    m9b5sl_03_evBoxOk 4 ⟨440, 441, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_92 :
    m9b5sl_03_evBoxOk 4 ⟨441, 442, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_93 :
    m9b5sl_03_evBoxOk 4 ⟨442, 443, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_94 :
    m9b5sl_03_evBoxOk 4 ⟨443, 444, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_95 :
    m9b5sl_03_evBoxOk 4 ⟨444, 445, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_96 :
    m9b5sl_03_evBoxOk 4 ⟨445, 446, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_97 :
    m9b5sl_03_evBoxOk 4 ⟨446, 447, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_98 :
    m9b5sl_03_evBoxOk 4 ⟨447, 448, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_99 :
    m9b5sl_03_evBoxOk 4 ⟨448, 449, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_100 :
    m9b5sl_03_evBoxOk 4 ⟨449, 450, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_101 :
    m9b5sl_03_evBoxOk 4 ⟨450, 451, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_102 :
    m9b5sl_03_evBoxOk 4 ⟨451, 452, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_103 :
    m9b5sl_03_evBoxOk 4 ⟨452, 453, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_104 :
    m9b5sl_03_evBoxOk 4 ⟨453, 454, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_105 :
    m9b5sl_03_evBoxOk 4 ⟨454, 455, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_106 :
    m9b5sl_03_evBoxOk 4 ⟨455, 456, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_107 :
    m9b5sl_03_evBoxOk 4 ⟨456, 457, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_108 :
    m9b5sl_03_evBoxOk 4 ⟨457, 458, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_109 :
    m9b5sl_03_evBoxOk 4 ⟨458, 459, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_110 :
    m9b5sl_03_evBoxOk 4 ⟨459, 460, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_111 :
    m9b5sl_03_evBoxOk 4 ⟨460, 461, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_112 :
    m9b5sl_03_evBoxOk 4 ⟨461, 462, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_113 :
    m9b5sl_03_evBoxOk 4 ⟨462, 463, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_114 :
    m9b5sl_03_evBoxOk 4 ⟨463, 464, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_115 :
    m9b5sl_03_evBoxOk 4 ⟨464, 465, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_116 :
    m9b5sl_03_evBoxOk 4 ⟨465, 466, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_117 :
    m9b5sl_03_evBoxOk 4 ⟨466, 467, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_118 :
    m9b5sl_03_evBoxOk 4 ⟨467, 468, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_119 :
    m9b5sl_03_evBoxOk 4 ⟨468, 469, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_120 :
    m9b5sl_03_evBoxOk 4 ⟨469, 470, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_121 :
    m9b5sl_03_evBoxOk 4 ⟨470, 471, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_122 :
    m9b5sl_03_evBoxOk 4 ⟨471, 472, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_123 :
    m9b5sl_03_evBoxOk 4 ⟨472, 473, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_124 :
    m9b5sl_03_evBoxOk 4 ⟨473, 474, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_125 :
    m9b5sl_03_evBoxOk 4 ⟨474, 475, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_126 :
    m9b5sl_03_evBoxOk 4 ⟨475, 476, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_127 :
    m9b5sl_03_evBoxOk 4 ⟨476, 477, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_128 :
    m9b5sl_03_evBoxOk 4 ⟨477, 478, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_129 :
    m9b5sl_03_evBoxOk 4 ⟨478, 479, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_130 :
    m9b5sl_03_evBoxOk 4 ⟨479, 480, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_131 :
    m9b5sl_03_evBoxOk 4 ⟨480, 481, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_132 :
    m9b5sl_03_evBoxOk 4 ⟨481, 482, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_133 :
    m9b5sl_03_evBoxOk 4 ⟨482, 483, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_134 :
    m9b5sl_03_evBoxOk 4 ⟨483, 484, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_135 :
    m9b5sl_03_evBoxOk 4 ⟨484, 485, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_136 :
    m9b5sl_03_evBoxOk 4 ⟨485, 486, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_137 :
    m9b5sl_03_evBoxOk 4 ⟨486, 487, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_138 :
    m9b5sl_03_evBoxOk 4 ⟨487, 488, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_139 :
    m9b5sl_03_evBoxOk 4 ⟨488, 489, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_140 :
    m9b5sl_03_evBoxOk 4 ⟨489, 490, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_141 :
    m9b5sl_03_evBoxOk 4 ⟨490, 491, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_142 :
    m9b5sl_03_evBoxOk 4 ⟨491, 492, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_143 :
    m9b5sl_03_evBoxOk 4 ⟨492, 493, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_144 :
    m9b5sl_03_evBoxOk 4 ⟨493, 494, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_145 :
    m9b5sl_03_evBoxOk 4 ⟨494, 495, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_146 :
    m9b5sl_03_evBoxOk 4 ⟨495, 496, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_147 :
    m9b5sl_03_evBoxOk 4 ⟨496, 497, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_148 :
    m9b5sl_03_evBoxOk 4 ⟨497, 498, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_149 :
    m9b5sl_03_evBoxOk 4 ⟨498, 499, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_150 :
    m9b5sl_03_evBoxOk 4 ⟨499, 500, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_151 :
    m9b5sl_03_evBoxOk 4 ⟨500, 501, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_152 :
    m9b5sl_03_evBoxOk 4 ⟨501, 502, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_153 :
    m9b5sl_03_evBoxOk 4 ⟨502, 503, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_154 :
    m9b5sl_03_evBoxOk 4 ⟨503, 504, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_155 :
    m9b5sl_03_evBoxOk 4 ⟨504, 505, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_156 :
    m9b5sl_03_evBoxOk 4 ⟨505, 506, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_157 :
    m9b5sl_03_evBoxOk 4 ⟨506, 507, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_158 :
    m9b5sl_03_evBoxOk 4 ⟨507, 508, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_159 :
    m9b5sl_03_evBoxOk 4 ⟨508, 509, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_160 :
    m9b5sl_03_evBoxOk 4 ⟨509, 510, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_161 :
    m9b5sl_03_evBoxOk 4 ⟨510, 511, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_162 :
    m9b5sl_03_evBoxOk 4 ⟨511, 512, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_163 :
    m9b5sl_03_evBoxOk 4 ⟨512, 513, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_164 :
    m9b5sl_03_evBoxOk 4 ⟨513, 514, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_165 :
    m9b5sl_03_evBoxOk 4 ⟨514, 515, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_166 :
    m9b5sl_03_evBoxOk 4 ⟨515, 516, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_167 :
    m9b5sl_03_evBoxOk 4 ⟨516, 517, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_168 :
    m9b5sl_03_evBoxOk 4 ⟨517, 518, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_169 :
    m9b5sl_03_evBoxOk 4 ⟨518, 519, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_170 :
    m9b5sl_03_evBoxOk 4 ⟨519, 520, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_171 :
    m9b5sl_03_evBoxOk 4 ⟨520, 521, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_172 :
    m9b5sl_03_evBoxOk 4 ⟨521, 522, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_173 :
    m9b5sl_03_evBoxOk 4 ⟨522, 523, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_174 :
    m9b5sl_03_evBoxOk 4 ⟨523, 524, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_175 :
    m9b5sl_03_evBoxOk 4 ⟨524, 525, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_176 :
    m9b5sl_03_evBoxOk 4 ⟨525, 526, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_177 :
    m9b5sl_03_evBoxOk 4 ⟨526, 527, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_178 :
    m9b5sl_03_evBoxOk 4 ⟨527, 528, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_179 :
    m9b5sl_03_evBoxOk 4 ⟨528, 529, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_180 :
    m9b5sl_03_evBoxOk 4 ⟨529, 530, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_181 :
    m9b5sl_03_evBoxOk 4 ⟨530, 531, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_182 :
    m9b5sl_03_evBoxOk 4 ⟨531, 532, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_183 :
    m9b5sl_03_evBoxOk 4 ⟨532, 533, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_184 :
    m9b5sl_03_evBoxOk 4 ⟨533, 534, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_185 :
    m9b5sl_03_evBoxOk 4 ⟨534, 535, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_186 :
    m9b5sl_03_evBoxOk 4 ⟨535, 536, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_187 :
    m9b5sl_03_evBoxOk 4 ⟨536, 537, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_188 :
    m9b5sl_03_evBoxOk 4 ⟨537, 538, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_189 :
    m9b5sl_03_evBoxOk 4 ⟨538, 539, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_190 :
    m9b5sl_03_evBoxOk 4 ⟨539, 540, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_191 :
    m9b5sl_03_evBoxOk 4 ⟨540, 541, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_192 :
    m9b5sl_03_evBoxOk 4 ⟨541, 542, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_193 :
    m9b5sl_03_evBoxOk 4 ⟨542, 543, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_194 :
    m9b5sl_03_evBoxOk 4 ⟨543, 544, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_195 :
    m9b5sl_03_evBoxOk 4 ⟨544, 545, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_196 :
    m9b5sl_03_evBoxOk 4 ⟨545, 546, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_197 :
    m9b5sl_03_evBoxOk 4 ⟨546, 547, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_198 :
    m9b5sl_03_evBoxOk 4 ⟨547, 548, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_199 :
    m9b5sl_03_evBoxOk 4 ⟨548, 549, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_200 :
    m9b5sl_03_evBoxOk 4 ⟨549, 550, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_201 :
    m9b5sl_03_evBoxOk 4 ⟨550, 551, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_202 :
    m9b5sl_03_evBoxOk 4 ⟨551, 552, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_203 :
    m9b5sl_03_evBoxOk 4 ⟨552, 553, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_204 :
    m9b5sl_03_evBoxOk 4 ⟨553, 554, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_205 :
    m9b5sl_03_evBoxOk 4 ⟨554, 555, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_206 :
    m9b5sl_03_evBoxOk 4 ⟨555, 556, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_207 :
    m9b5sl_03_evBoxOk 4 ⟨556, 557, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_208 :
    m9b5sl_03_evBoxOk 4 ⟨557, 558, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_209 :
    m9b5sl_03_evBoxOk 4 ⟨558, 559, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_210 :
    m9b5sl_03_evBoxOk 4 ⟨559, 560, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_211 :
    m9b5sl_03_evBoxOk 4 ⟨560, 561, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_212 :
    m9b5sl_03_evBoxOk 4 ⟨561, 562, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_213 :
    m9b5sl_03_evBoxOk 4 ⟨562, 563, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_214 :
    m9b5sl_03_evBoxOk 4 ⟨563, 564, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_215 :
    m9b5sl_03_evBoxOk 4 ⟨564, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_216 :
    m9b5sl_03_evBoxOk 4 ⟨565, 566, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_217 :
    m9b5sl_03_evBoxOk 4 ⟨566, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_218 :
    m9b5sl_03_evBoxOk 4 ⟨567, 568, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_219 :
    m9b5sl_03_evBoxOk 4 ⟨568, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_220 :
    m9b5sl_03_evBoxOk 4 ⟨569, 570, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_221 :
    m9b5sl_03_evBoxOk 4 ⟨570, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_222 :
    m9b5sl_03_evBoxOk 4 ⟨571, 572, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_223 :
    m9b5sl_03_evBoxOk 4 ⟨572, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_224 :
    m9b5sl_03_evBoxOk 4 ⟨573, 574, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_225 :
    m9b5sl_03_evBoxOk 4 ⟨574, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_226 :
    m9b5sl_03_evBoxOk 4 ⟨575, 576, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_227 :
    m9b5sl_03_evBoxOk 4 ⟨576, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_228 :
    m9b5sl_03_evBoxOk 4 ⟨577, 578, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_229 :
    m9b5sl_03_evBoxOk 4 ⟨578, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_230 :
    m9b5sl_03_evBoxOk 4 ⟨579, 580, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_231 :
    m9b5sl_03_evBoxOk 4 ⟨580, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_232 :
    m9b5sl_03_evBoxOk 4 ⟨581, 582, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_233 :
    m9b5sl_03_evBoxOk 4 ⟨582, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_234 :
    m9b5sl_03_evBoxOk 4 ⟨583, 584, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_235 :
    m9b5sl_03_evBoxOk 4 ⟨584, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_236 :
    m9b5sl_03_evBoxOk 4 ⟨585, 586, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_237 :
    m9b5sl_03_evBoxOk 4 ⟨586, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_238 :
    m9b5sl_03_evBoxOk 4 ⟨587, 588, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_239 :
    m9b5sl_03_evBoxOk 4 ⟨588, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_240 :
    m9b5sl_03_evBoxOk 4 ⟨589, 590, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_241 :
    m9b5sl_03_evBoxOk 4 ⟨590, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_242 :
    m9b5sl_03_evBoxOk 4 ⟨591, 592, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_243 :
    m9b5sl_03_evBoxOk 4 ⟨592, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_244 :
    m9b5sl_03_evBoxOk 4 ⟨593, 594, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_245 :
    m9b5sl_03_evBoxOk 4 ⟨594, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_246 :
    m9b5sl_03_evBoxOk 4 ⟨595, 596, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_247 :
    m9b5sl_03_evBoxOk 4 ⟨596, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_248 :
    m9b5sl_03_evBoxOk 4 ⟨597, 598, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_249 :
    m9b5sl_03_evBoxOk 4 ⟨598, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_250 :
    m9b5sl_03_evBoxOk 4 ⟨599, 600, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_251 :
    m9b5sl_03_evBoxOk 4 ⟨600, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_252 :
    m9b5sl_03_evBoxOk 4 ⟨601, 602, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_253 :
    m9b5sl_03_evBoxOk 4 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_254 :
    m9b5sl_03_evBoxOk 4 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_255 :
    m9b5sl_03_evBoxOk 4 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_256 :
    m9b5sl_03_evBoxOk 4 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_257 :
    m9b5sl_03_evBoxOk 4 ⟨606, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_258 :
    m9b5sl_03_evBoxOk 4 ⟨607, 608, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_259 :
    m9b5sl_03_evBoxOk 4 ⟨608, 609, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_260 :
    m9b5sl_03_evBoxOk 4 ⟨609, 610, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_261 :
    m9b5sl_03_evBoxOk 4 ⟨610, 611, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_262 :
    m9b5sl_03_evBoxOk 4 ⟨611, 612, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_263 :
    m9b5sl_03_evBoxOk 4 ⟨612, 613, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_264 :
    m9b5sl_03_evBoxOk 4 ⟨613, 614, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_265 :
    m9b5sl_03_evBoxOk 4 ⟨614, 615, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_266 :
    m9b5sl_03_evBoxOk 4 ⟨615, 616, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_267 :
    m9b5sl_03_evBoxOk 4 ⟨616, 617, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_268 :
    m9b5sl_03_evBoxOk 4 ⟨617, 618, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_269 :
    m9b5sl_03_evBoxOk 4 ⟨618, 619, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_270 :
    m9b5sl_03_evBoxOk 4 ⟨619, 620, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_271 :
    m9b5sl_03_evBoxOk 4 ⟨620, 621, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_272 :
    m9b5sl_03_evBoxOk 4 ⟨621, 622, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_273 :
    m9b5sl_03_evBoxOk 4 ⟨622, 623, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_274 :
    m9b5sl_03_evBoxOk 4 ⟨623, 624, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_275 :
    m9b5sl_03_evBoxOk 4 ⟨624, 625, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_276 :
    m9b5sl_03_evBoxOk 4 ⟨625, 626, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_277 :
    m9b5sl_03_evBoxOk 4 ⟨626, 627, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_278 :
    m9b5sl_03_evBoxOk 4 ⟨627, 628, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_279 :
    m9b5sl_03_evBoxOk 4 ⟨628, 629, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_280 :
    m9b5sl_03_evBoxOk 4 ⟨629, 630, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_281 :
    m9b5sl_03_evBoxOk 4 ⟨630, 631, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_282 :
    m9b5sl_03_evBoxOk 4 ⟨631, 632, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_283 :
    m9b5sl_03_evBoxOk 4 ⟨632, 633, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_284 :
    m9b5sl_03_evBoxOk 4 ⟨633, 634, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_285 :
    m9b5sl_03_evBoxOk 4 ⟨634, 635, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_286 :
    m9b5sl_03_evBoxOk 4 ⟨635, 636, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_287 :
    m9b5sl_03_evBoxOk 4 ⟨636, 637, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_288 :
    m9b5sl_03_evBoxOk 4 ⟨637, 638, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_289 :
    m9b5sl_03_evBoxOk 4 ⟨638, 639, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_290 :
    m9b5sl_03_evBoxOk 4 ⟨639, 640, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_291 :
    m9b5sl_03_evBoxOk 4 ⟨640, 641, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_292 :
    m9b5sl_03_evBoxOk 4 ⟨641, 642, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_293 :
    m9b5sl_03_evBoxOk 4 ⟨642, 643, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_294 :
    m9b5sl_03_evBoxOk 4 ⟨643, 644, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_295 :
    m9b5sl_03_evBoxOk 4 ⟨644, 645, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_296 :
    m9b5sl_03_evBoxOk 4 ⟨645, 646, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_297 :
    m9b5sl_03_evBoxOk 4 ⟨646, 647, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_298 :
    m9b5sl_03_evBoxOk 4 ⟨647, 648, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_299 :
    m9b5sl_03_evBoxOk 4 ⟨648, 649, 64, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_300 :
    m9b5sl_03_evBoxOk 4 ⟨1298, 1299, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_301 :
    m9b5sl_03_evBoxOk 4 ⟨1299, 1300, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_302 :
    m9b5sl_03_evBoxOk 4 ⟨1300, 1301, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_303 :
    m9b5sl_03_evBoxOk 4 ⟨1301, 1302, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_304 :
    m9b5sl_03_evBoxOk 4 ⟨1302, 1303, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_305 :
    m9b5sl_03_evBoxOk 4 ⟨1303, 1304, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_306 :
    m9b5sl_03_evBoxOk 4 ⟨1304, 1305, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_307 :
    m9b5sl_03_evBoxOk 4 ⟨1305, 1306, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_308 :
    m9b5sl_03_evBoxOk 4 ⟨1306, 1307, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_309 :
    m9b5sl_03_evBoxOk 4 ⟨1307, 1308, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_310 :
    m9b5sl_03_evBoxOk 4 ⟨1308, 1309, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_311 :
    m9b5sl_03_evBoxOk 4 ⟨1309, 1310, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_312 :
    m9b5sl_03_evBoxOk 4 ⟨1310, 1311, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_313 :
    m9b5sl_03_evBoxOk 4 ⟨1311, 1312, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_314 :
    m9b5sl_03_evBoxOk 4 ⟨1312, 1313, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_315 :
    m9b5sl_03_evBoxOk 4 ⟨1313, 1314, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_316 :
    m9b5sl_03_evBoxOk 4 ⟨657, 658, 64, 19, 9, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_317 :
    m9b5sl_03_evBoxOk 4 ⟨658, 659, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_318 :
    m9b5sl_03_evBoxOk 4 ⟨659, 660, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_319 :
    m9b5sl_03_evBoxOk 4 ⟨660, 661, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_320 :
    m9b5sl_03_evBoxOk 4 ⟨661, 662, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_321 :
    m9b5sl_03_evBoxOk 4 ⟨662, 663, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_322 :
    m9b5sl_03_evBoxOk 4 ⟨663, 664, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_323 :
    m9b5sl_03_evBoxOk 4 ⟨664, 665, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_324 :
    m9b5sl_03_evBoxOk 4 ⟨665, 666, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_325 :
    m9b5sl_03_evBoxOk 4 ⟨666, 667, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_326 :
    m9b5sl_03_evBoxOk 4 ⟨667, 668, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_327 :
    m9b5sl_03_evBoxOk 4 ⟨668, 669, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_328 :
    m9b5sl_03_evBoxOk 4 ⟨669, 670, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_329 :
    m9b5sl_03_evBoxOk 4 ⟨670, 671, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_330 :
    m9b5sl_03_evBoxOk 4 ⟨671, 672, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_331 :
    m9b5sl_03_evBoxOk 4 ⟨672, 673, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_332 :
    m9b5sl_03_evBoxOk 4 ⟨673, 674, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_333 :
    m9b5sl_03_evBoxOk 4 ⟨674, 675, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_334 :
    m9b5sl_03_evBoxOk 4 ⟨675, 676, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_335 :
    m9b5sl_03_evBoxOk 4 ⟨676, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_336 :
    m9b5sl_03_evBoxOk 4 ⟨677, 678, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_337 :
    m9b5sl_03_evBoxOk 4 ⟨678, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_338 :
    m9b5sl_03_evBoxOk 4 ⟨679, 680, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_339 :
    m9b5sl_03_evBoxOk 4 ⟨680, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_340 :
    m9b5sl_03_evBoxOk 4 ⟨681, 682, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_341 :
    m9b5sl_03_evBoxOk 4 ⟨682, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_342 :
    m9b5sl_03_evBoxOk 4 ⟨683, 684, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_343 :
    m9b5sl_03_evBoxOk 4 ⟨684, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_344 :
    m9b5sl_03_evBoxOk 4 ⟨685, 686, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_345 :
    m9b5sl_03_evBoxOk 4 ⟨686, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_346 :
    m9b5sl_03_evBoxOk 4 ⟨687, 688, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_347 :
    m9b5sl_03_evBoxOk 4 ⟨688, 689, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_348 :
    m9b5sl_03_evBoxOk 4 ⟨689, 691, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_349 :
    m9b5sl_03_evBoxOk 4 ⟨691, 693, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_350 :
    m9b5sl_03_evBoxOk 4 ⟨693, 695, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_351 :
    m9b5sl_03_evBoxOk 4 ⟨695, 697, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_352 :
    m9b5sl_03_evBoxOk 4 ⟨697, 699, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_353 :
    m9b5sl_03_evBoxOk 4 ⟨699, 701, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_354 :
    m9b5sl_03_evBoxOk 4 ⟨701, 703, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_355 :
    m9b5sl_03_evBoxOk 4 ⟨703, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_356 :
    m9b5sl_03_evBoxOk 4 ⟨705, 707, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_357 :
    m9b5sl_03_evBoxOk 4 ⟨707, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_358 :
    m9b5sl_03_evBoxOk 4 ⟨709, 711, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_359 :
    m9b5sl_03_evBoxOk 4 ⟨711, 713, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_360 :
    m9b5sl_03_evBoxOk 4 ⟨713, 715, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_361 :
    m9b5sl_03_evBoxOk 4 ⟨715, 717, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_362 :
    m9b5sl_03_evBoxOk 4 ⟨717, 719, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_363 :
    m9b5sl_03_evBoxOk 4 ⟨719, 721, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_364 :
    m9b5sl_03_evBoxOk 4 ⟨721, 723, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_365 :
    m9b5sl_03_evBoxOk 4 ⟨723, 725, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_366 :
    m9b5sl_03_evBoxOk 4 ⟨725, 727, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_367 :
    m9b5sl_03_evBoxOk 4 ⟨727, 729, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_368 :
    m9b5sl_03_evBoxOk 4 ⟨729, 731, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_369 :
    m9b5sl_03_evBoxOk 4 ⟨731, 733, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_370 :
    m9b5sl_03_evBoxOk 4 ⟨733, 735, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_371 :
    m9b5sl_03_evBoxOk 4 ⟨735, 737, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_372 :
    m9b5sl_03_evBoxOk 4 ⟨737, 741, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_373 :
    m9b5sl_03_evBoxOk 4 ⟨741, 745, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_374 :
    m9b5sl_03_evBoxOk 4 ⟨745, 749, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_375 :
    m9b5sl_03_evBoxOk 4 ⟨749, 753, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_376 :
    m9b5sl_03_evBoxOk 4 ⟨753, 757, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_377 :
    m9b5sl_03_evBoxOk 4 ⟨757, 761, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_378 :
    m9b5sl_03_evBoxOk 4 ⟨761, 765, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_379 :
    m9b5sl_03_evBoxOk 4 ⟨765, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_380 :
    m9b5sl_03_evBoxOk 4 ⟨769, 773, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_381 :
    m9b5sl_03_evBoxOk 4 ⟨773, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_382 :
    m9b5sl_03_evBoxOk 4 ⟨777, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_383 :
    m9b5sl_03_evBoxOk 4 ⟨781, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_384 :
    m9b5sl_03_evBoxOk 4 ⟨785, 789, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_385 :
    m9b5sl_03_evBoxOk 4 ⟨789, 793, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_386 :
    m9b5sl_03_evBoxOk 4 ⟨793, 797, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_387 :
    m9b5sl_03_evBoxOk 4 ⟨797, 801, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_388 :
    m9b5sl_03_evBoxOk 4 ⟨801, 805, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_389 :
    m9b5sl_03_evBoxOk 4 ⟨805, 809, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_390 :
    m9b5sl_03_evBoxOk 4 ⟨809, 813, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_391 :
    m9b5sl_03_evBoxOk 4 ⟨813, 817, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_392 :
    m9b5sl_03_evBoxOk 4 ⟨817, 821, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_393 :
    m9b5sl_03_evBoxOk 4 ⟨821, 825, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_394 :
    m9b5sl_03_evBoxOk 4 ⟨825, 829, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_395 :
    m9b5sl_03_evBoxOk 4 ⟨829, 837, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_396 :
    m9b5sl_03_evBoxOk 4 ⟨837, 845, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_397 :
    m9b5sl_03_evBoxOk 4 ⟨845, 853, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_398 :
    m9b5sl_03_evBoxOk 4 ⟨853, 861, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_399 :
    m9b5sl_03_evBoxOk 4 ⟨861, 869, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_400 :
    m9b5sl_03_evBoxOk 4 ⟨869, 877, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_401 :
    m9b5sl_03_evBoxOk 4 ⟨877, 885, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_402 :
    m9b5sl_03_evBoxOk 4 ⟨885, 893, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_403 :
    m9b5sl_03_evBoxOk 4 ⟨893, 901, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_404 :
    m9b5sl_03_evBoxOk 4 ⟨901, 909, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_405 :
    m9b5sl_03_evBoxOk 4 ⟨909, 917, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_406 :
    m9b5sl_03_evBoxOk 4 ⟨917, 925, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_407 :
    m9b5sl_03_evBoxOk 4 ⟨925, 933, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_408 :
    m9b5sl_03_evBoxOk 4 ⟨933, 941, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_409 :
    m9b5sl_03_evBoxOk 4 ⟨941, 949, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_410 :
    m9b5sl_03_evBoxOk 4 ⟨949, 957, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_411 :
    m9b5sl_03_evBoxOk 4 ⟨957, 965, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_412 :
    m9b5sl_03_evBoxOk 4 ⟨965, 973, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_413 :
    m9b5sl_03_evBoxOk 4 ⟨973, 981, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_414 :
    m9b5sl_03_evBoxOk 4 ⟨981, 989, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_415 :
    m9b5sl_03_evBoxOk 4 ⟨989, 997, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_416 :
    m9b5sl_03_evBoxOk 4 ⟨997, 1013, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_417 :
    m9b5sl_03_evBoxOk 4 ⟨1013, 1029, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_418 :
    m9b5sl_03_evBoxOk 4 ⟨1029, 1045, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_419 :
    m9b5sl_03_evBoxOk 4 ⟨1045, 1061, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_420 :
    m9b5sl_03_evBoxOk 4 ⟨1061, 1077, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_421 :
    m9b5sl_03_evBoxOk 4 ⟨1077, 1093, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_422 :
    m9b5sl_03_evBoxOk 4 ⟨1093, 1109, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_423 :
    m9b5sl_03_evBoxOk 4 ⟨1109, 1125, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_424 :
    m9b5sl_03_evBoxOk 4 ⟨1125, 1141, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_425 :
    m9b5sl_03_evBoxOk 4 ⟨1141, 1157, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_426 :
    m9b5sl_03_evBoxOk 4 ⟨1157, 1173, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_427 :
    m9b5sl_03_evBoxOk 4 ⟨1173, 1189, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_428 :
    m9b5sl_03_evBoxOk 4 ⟨1189, 1205, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_429 :
    m9b5sl_03_evBoxOk 4 ⟨1205, 1221, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_430 :
    m9b5sl_03_evBoxOk 4 ⟨1221, 1237, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_431 :
    m9b5sl_03_evBoxOk 4 ⟨1237, 1253, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_432 :
    m9b5sl_03_evBoxOk 4 ⟨1253, 1269, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_433 :
    m9b5sl_03_evBoxOk 4 ⟨1269, 1285, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_434 :
    m9b5sl_03_evBoxOk 4 ⟨1285, 1301, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_435 :
    m9b5sl_03_evBoxOk 4 ⟨1301, 1317, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_436 :
    m9b5sl_03_evBoxOk 4 ⟨1317, 1333, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_437 :
    m9b5sl_03_evBoxOk 4 ⟨1333, 1365, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_438 :
    m9b5sl_03_evBoxOk 4 ⟨1365, 1397, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_439 :
    m9b5sl_03_evBoxOk 4 ⟨1397, 1429, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_440 :
    m9b5sl_03_evBoxOk 4 ⟨1429, 1461, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_441 :
    m9b5sl_03_evBoxOk 4 ⟨1461, 1493, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_442 :
    m9b5sl_03_evBoxOk 4 ⟨1493, 1525, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_443 :
    m9b5sl_03_evBoxOk 4 ⟨1525, 1557, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_444 :
    m9b5sl_03_evBoxOk 4 ⟨1557, 1589, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_445 :
    m9b5sl_03_evBoxOk 4 ⟨1589, 1621, 64, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_446 :
    m9b5sl_03_evBoxOk 4 ⟨1621, 1653, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_447 :
    m9b5sl_03_evBoxOk 4 ⟨1653, 1685, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_448 :
    m9b5sl_03_evBoxOk 4 ⟨1685, 1717, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_449 :
    m9b5sl_03_evBoxOk 4 ⟨1717, 1749, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_450 :
    m9b5sl_03_evBoxOk 4 ⟨1749, 1781, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_451 :
    m9b5sl_03_evBoxOk 4 ⟨1781, 1813, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_452 :
    m9b5sl_03_evBoxOk 4 ⟨1813, 1845, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_453 :
    m9b5sl_03_evBoxOk 4 ⟨1845, 1877, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_454 :
    m9b5sl_03_evBoxOk 4 ⟨1877, 1909, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_455 :
    m9b5sl_03_evBoxOk 4 ⟨1909, 1941, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_456 :
    m9b5sl_03_evBoxOk 4 ⟨1941, 1973, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_457 :
    m9b5sl_03_evBoxOk 4 ⟨1973, 2037, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_458 :
    m9b5sl_03_evBoxOk 4 ⟨2037, 2101, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_459 :
    m9b5sl_03_evBoxOk 4 ⟨2101, 2165, 64, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_460 :
    m9b5sl_03_evBoxOk 4 ⟨2165, 2229, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_461 :
    m9b5sl_03_evBoxOk 4 ⟨2229, 2293, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_462 :
    m9b5sl_03_evBoxOk 4 ⟨2293, 2357, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_463 :
    m9b5sl_03_evBoxOk 4 ⟨2357, 2421, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_464 :
    m9b5sl_03_evBoxOk 4 ⟨2421, 2485, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_465 :
    m9b5sl_03_evBoxOk 4 ⟨2485, 2549, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_466 :
    m9b5sl_03_evBoxOk 4 ⟨2549, 2613, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_467 :
    m9b5sl_03_evBoxOk 4 ⟨2613, 2677, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_468 :
    m9b5sl_03_evBoxOk 4 ⟨2677, 2741, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_469 :
    m9b5sl_03_evBoxOk 4 ⟨2741, 2805, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_470 :
    m9b5sl_03_evBoxOk 4 ⟨2805, 2869, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_471 :
    m9b5sl_03_evBoxOk 4 ⟨2869, 2933, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_472 :
    m9b5sl_03_evBoxOk 4 ⟨2933, 2997, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_473 :
    m9b5sl_03_evBoxOk 4 ⟨2997, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_m11 m9b5sl_03_m12 m9b5sl_03_m22
      m9b5sl_03_m11Col m9b5sl_03_m12Col m9b5sl_03_m22Col
      m9b5sl_03_hsI m9b5sl_03_hσI m9b5sl_03_heI
      4 48 1
      399 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_m11 m9b5sl_03_m12 m9b5sl_03_m22
      m9b5sl_03_m11Col m9b5sl_03_m12Col m9b5sl_03_m22Col
      m9b5sl_03_hsI m9b5sl_03_hσI m9b5sl_03_heI
      4 48 1
      5 1 (m9b5sl_03_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_59 <|
  hr
private theorem m9b5sl_03_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_m11 m9b5sl_03_m12 m9b5sl_03_m22
      m9b5sl_03_m11Col m9b5sl_03_m12Col m9b5sl_03_m22Col
      m9b5sl_03_hsI m9b5sl_03_hσI m9b5sl_03_heI
      4 48 1
      469 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_m11 m9b5sl_03_m12 m9b5sl_03_m22
      m9b5sl_03_m11Col m9b5sl_03_m12Col m9b5sl_03_m22Col
      m9b5sl_03_hsI m9b5sl_03_hσI m9b5sl_03_heI
      4 48 1
      399 64 (m9b5sl_03_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_119 <|
  hr
private theorem m9b5sl_03_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_m11 m9b5sl_03_m12 m9b5sl_03_m22
      m9b5sl_03_m11Col m9b5sl_03_m12Col m9b5sl_03_m22Col
      m9b5sl_03_hsI m9b5sl_03_hσI m9b5sl_03_heI
      4 48 1
      529 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_m11 m9b5sl_03_m12 m9b5sl_03_m22
      m9b5sl_03_m11Col m9b5sl_03_m12Col m9b5sl_03_m22Col
      m9b5sl_03_hsI m9b5sl_03_hσI m9b5sl_03_heI
      4 48 1
      469 64 (m9b5sl_03_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_179 <|
  hr
private theorem m9b5sl_03_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_m11 m9b5sl_03_m12 m9b5sl_03_m22
      m9b5sl_03_m11Col m9b5sl_03_m12Col m9b5sl_03_m22Col
      m9b5sl_03_hsI m9b5sl_03_hσI m9b5sl_03_heI
      4 48 1
      589 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_m11 m9b5sl_03_m12 m9b5sl_03_m22
      m9b5sl_03_m11Col m9b5sl_03_m12Col m9b5sl_03_m22Col
      m9b5sl_03_hsI m9b5sl_03_hσI m9b5sl_03_heI
      4 48 1
      529 64 (m9b5sl_03_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_239 <|
  hr
private theorem m9b5sl_03_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_m11 m9b5sl_03_m12 m9b5sl_03_m22
      m9b5sl_03_m11Col m9b5sl_03_m12Col m9b5sl_03_m22Col
      m9b5sl_03_hsI m9b5sl_03_hσI m9b5sl_03_heI
      4 48 1
      649 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_m11 m9b5sl_03_m12 m9b5sl_03_m22
      m9b5sl_03_m11Col m9b5sl_03_m12Col m9b5sl_03_m22Col
      m9b5sl_03_hsI m9b5sl_03_hσI m9b5sl_03_heI
      4 48 1
      589 64 (m9b5sl_03_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_299 <|
  hr
private theorem m9b5sl_03_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_m11 m9b5sl_03_m12 m9b5sl_03_m22
      m9b5sl_03_m11Col m9b5sl_03_m12Col m9b5sl_03_m22Col
      m9b5sl_03_hsI m9b5sl_03_hσI m9b5sl_03_heI
      4 48 1
      713 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_m11 m9b5sl_03_m12 m9b5sl_03_m22
      m9b5sl_03_m11Col m9b5sl_03_m12Col m9b5sl_03_m22Col
      m9b5sl_03_hsI m9b5sl_03_hσI m9b5sl_03_heI
      4 48 1
      649 64 (m9b5sl_03_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_359 <|
  hr
private theorem m9b5sl_03_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_m11 m9b5sl_03_m12 m9b5sl_03_m22
      m9b5sl_03_m11Col m9b5sl_03_m12Col m9b5sl_03_m22Col
      m9b5sl_03_hsI m9b5sl_03_hσI m9b5sl_03_heI
      4 48 1
      1061 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_m11 m9b5sl_03_m12 m9b5sl_03_m22
      m9b5sl_03_m11Col m9b5sl_03_m12Col m9b5sl_03_m22Col
      m9b5sl_03_hsI m9b5sl_03_hσI m9b5sl_03_heI
      4 48 1
      713 64 (m9b5sl_03_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_419 <|
  hr
private theorem m9b5sl_03_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_m11 m9b5sl_03_m12 m9b5sl_03_m22
      m9b5sl_03_m11Col m9b5sl_03_m12Col m9b5sl_03_m22Col
      m9b5sl_03_hsI m9b5sl_03_hσI m9b5sl_03_heI
      4 48 1
      1061 64 m9b5sl_03_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_ev4_473 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9b5sl_03_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_m11 m9b5sl_03_m12 m9b5sl_03_m22
      m9b5sl_03_m11Col m9b5sl_03_m12Col m9b5sl_03_m22Col
      m9b5sl_03_hsI m9b5sl_03_hσI m9b5sl_03_heI
      4 48 1
      5 1 m9b5sl_03_ev4_boxes = true :=
  m9b5sl_03_ev4_ok_s0 <|
  m9b5sl_03_ev4_ok_s1 <|
  m9b5sl_03_ev4_ok_s2 <|
  m9b5sl_03_ev4_ok_s3 <|
  m9b5sl_03_ev4_ok_s4 <|
  m9b5sl_03_ev4_ok_s5 <|
  m9b5sl_03_ev4_ok_s6 <|
  m9b5sl_03_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
