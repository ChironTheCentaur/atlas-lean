/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B05bCore

/-!
# Mixed Even Chunk 2 for `[0.515,0.516]x[1.3075,1.31]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m8b_05b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_05b_ev4_0 :
    m8b_05b_evBoxOk 4 ⟨320, 321, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_1 :
    m8b_05b_evBoxOk 4 ⟨321, 322, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_2 :
    m8b_05b_evBoxOk 4 ⟨322, 323, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_3 :
    m8b_05b_evBoxOk 4 ⟨323, 324, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_4 :
    m8b_05b_evBoxOk 4 ⟨324, 325, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_5 :
    m8b_05b_evBoxOk 4 ⟨325, 326, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_6 :
    m8b_05b_evBoxOk 4 ⟨326, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_7 :
    m8b_05b_evBoxOk 4 ⟨327, 328, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_8 :
    m8b_05b_evBoxOk 4 ⟨328, 329, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_9 :
    m8b_05b_evBoxOk 4 ⟨329, 330, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_10 :
    m8b_05b_evBoxOk 4 ⟨330, 331, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_11 :
    m8b_05b_evBoxOk 4 ⟨331, 332, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_12 :
    m8b_05b_evBoxOk 4 ⟨332, 333, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_13 :
    m8b_05b_evBoxOk 4 ⟨333, 334, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_14 :
    m8b_05b_evBoxOk 4 ⟨334, 335, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_15 :
    m8b_05b_evBoxOk 4 ⟨335, 336, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_16 :
    m8b_05b_evBoxOk 4 ⟨336, 337, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_17 :
    m8b_05b_evBoxOk 4 ⟨337, 338, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_18 :
    m8b_05b_evBoxOk 4 ⟨338, 339, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_19 :
    m8b_05b_evBoxOk 4 ⟨339, 340, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_20 :
    m8b_05b_evBoxOk 4 ⟨340, 341, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_21 :
    m8b_05b_evBoxOk 4 ⟨341, 342, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_22 :
    m8b_05b_evBoxOk 4 ⟨342, 343, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_23 :
    m8b_05b_evBoxOk 4 ⟨343, 344, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_24 :
    m8b_05b_evBoxOk 4 ⟨344, 345, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_25 :
    m8b_05b_evBoxOk 4 ⟨345, 347, 64, 22, 8, 2⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_26 :
    m8b_05b_evBoxOk 4 ⟨347, 349, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_27 :
    m8b_05b_evBoxOk 4 ⟨349, 351, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_28 :
    m8b_05b_evBoxOk 4 ⟨351, 353, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_29 :
    m8b_05b_evBoxOk 4 ⟨353, 355, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_30 :
    m8b_05b_evBoxOk 4 ⟨355, 357, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_31 :
    m8b_05b_evBoxOk 4 ⟨357, 359, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_32 :
    m8b_05b_evBoxOk 4 ⟨359, 361, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_33 :
    m8b_05b_evBoxOk 4 ⟨361, 363, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_34 :
    m8b_05b_evBoxOk 4 ⟨363, 365, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_35 :
    m8b_05b_evBoxOk 4 ⟨365, 367, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_36 :
    m8b_05b_evBoxOk 4 ⟨367, 369, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_37 :
    m8b_05b_evBoxOk 4 ⟨369, 371, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_38 :
    m8b_05b_evBoxOk 4 ⟨371, 373, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_39 :
    m8b_05b_evBoxOk 4 ⟨373, 375, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_40 :
    m8b_05b_evBoxOk 4 ⟨375, 377, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_41 :
    m8b_05b_evBoxOk 4 ⟨377, 379, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_42 :
    m8b_05b_evBoxOk 4 ⟨379, 381, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_43 :
    m8b_05b_evBoxOk 4 ⟨381, 383, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_44 :
    m8b_05b_evBoxOk 4 ⟨383, 385, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_45 :
    m8b_05b_evBoxOk 4 ⟨385, 387, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_46 :
    m8b_05b_evBoxOk 4 ⟨387, 389, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_47 :
    m8b_05b_evBoxOk 4 ⟨389, 391, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_48 :
    m8b_05b_evBoxOk 4 ⟨391, 393, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_49 :
    m8b_05b_evBoxOk 4 ⟨393, 395, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_50 :
    m8b_05b_evBoxOk 4 ⟨395, 397, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_51 :
    m8b_05b_evBoxOk 4 ⟨397, 399, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_52 :
    m8b_05b_evBoxOk 4 ⟨399, 401, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_53 :
    m8b_05b_evBoxOk 4 ⟨401, 403, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_54 :
    m8b_05b_evBoxOk 4 ⟨403, 405, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_55 :
    m8b_05b_evBoxOk 4 ⟨405, 407, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_56 :
    m8b_05b_evBoxOk 4 ⟨407, 409, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_57 :
    m8b_05b_evBoxOk 4 ⟨409, 411, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_58 :
    m8b_05b_evBoxOk 4 ⟨411, 413, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_59 :
    m8b_05b_evBoxOk 4 ⟨413, 415, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_60 :
    m8b_05b_evBoxOk 4 ⟨415, 417, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_61 :
    m8b_05b_evBoxOk 4 ⟨417, 419, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_62 :
    m8b_05b_evBoxOk 4 ⟨419, 421, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_63 :
    m8b_05b_evBoxOk 4 ⟨421, 423, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_64 :
    m8b_05b_evBoxOk 4 ⟨423, 425, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_65 :
    m8b_05b_evBoxOk 4 ⟨425, 427, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_66 :
    m8b_05b_evBoxOk 4 ⟨427, 429, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_67 :
    m8b_05b_evBoxOk 4 ⟨429, 431, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_68 :
    m8b_05b_evBoxOk 4 ⟨431, 433, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_69 :
    m8b_05b_evBoxOk 4 ⟨433, 435, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_70 :
    m8b_05b_evBoxOk 4 ⟨435, 437, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_71 :
    m8b_05b_evBoxOk 4 ⟨437, 439, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_72 :
    m8b_05b_evBoxOk 4 ⟨439, 441, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_73 :
    m8b_05b_evBoxOk 4 ⟨441, 443, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_74 :
    m8b_05b_evBoxOk 4 ⟨443, 445, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_75 :
    m8b_05b_evBoxOk 4 ⟨445, 447, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_76 :
    m8b_05b_evBoxOk 4 ⟨447, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_77 :
    m8b_05b_evBoxOk 4 ⟨449, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_78 :
    m8b_05b_evBoxOk 4 ⟨451, 453, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_79 :
    m8b_05b_evBoxOk 4 ⟨453, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_80 :
    m8b_05b_evBoxOk 4 ⟨455, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_81 :
    m8b_05b_evBoxOk 4 ⟨457, 459, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_82 :
    m8b_05b_evBoxOk 4 ⟨459, 461, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_83 :
    m8b_05b_evBoxOk 4 ⟨461, 463, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_84 :
    m8b_05b_evBoxOk 4 ⟨463, 465, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_85 :
    m8b_05b_evBoxOk 4 ⟨465, 467, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_86 :
    m8b_05b_evBoxOk 4 ⟨467, 469, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_87 :
    m8b_05b_evBoxOk 4 ⟨469, 471, 64, 21, 7, 2⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_88 :
    m8b_05b_evBoxOk 4 ⟨471, 472, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_89 :
    m8b_05b_evBoxOk 4 ⟨472, 473, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_90 :
    m8b_05b_evBoxOk 4 ⟨473, 474, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_91 :
    m8b_05b_evBoxOk 4 ⟨474, 475, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_92 :
    m8b_05b_evBoxOk 4 ⟨475, 476, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_93 :
    m8b_05b_evBoxOk 4 ⟨476, 477, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_94 :
    m8b_05b_evBoxOk 4 ⟨477, 478, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_95 :
    m8b_05b_evBoxOk 4 ⟨478, 479, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_96 :
    m8b_05b_evBoxOk 4 ⟨479, 480, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_97 :
    m8b_05b_evBoxOk 4 ⟨480, 481, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_98 :
    m8b_05b_evBoxOk 4 ⟨481, 482, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_99 :
    m8b_05b_evBoxOk 4 ⟨482, 483, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_100 :
    m8b_05b_evBoxOk 4 ⟨483, 484, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_101 :
    m8b_05b_evBoxOk 4 ⟨484, 485, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_102 :
    m8b_05b_evBoxOk 4 ⟨485, 486, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_103 :
    m8b_05b_evBoxOk 4 ⟨486, 487, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_104 :
    m8b_05b_evBoxOk 4 ⟨487, 488, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_105 :
    m8b_05b_evBoxOk 4 ⟨488, 489, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_106 :
    m8b_05b_evBoxOk 4 ⟨489, 490, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_107 :
    m8b_05b_evBoxOk 4 ⟨490, 491, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_108 :
    m8b_05b_evBoxOk 4 ⟨491, 492, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_109 :
    m8b_05b_evBoxOk 4 ⟨492, 493, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_110 :
    m8b_05b_evBoxOk 4 ⟨493, 494, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_111 :
    m8b_05b_evBoxOk 4 ⟨494, 495, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_112 :
    m8b_05b_evBoxOk 4 ⟨495, 496, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_113 :
    m8b_05b_evBoxOk 4 ⟨496, 497, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_114 :
    m8b_05b_evBoxOk 4 ⟨497, 498, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_115 :
    m8b_05b_evBoxOk 4 ⟨498, 499, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_116 :
    m8b_05b_evBoxOk 4 ⟨499, 500, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_117 :
    m8b_05b_evBoxOk 4 ⟨500, 501, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_118 :
    m8b_05b_evBoxOk 4 ⟨501, 502, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_119 :
    m8b_05b_evBoxOk 4 ⟨502, 503, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_120 :
    m8b_05b_evBoxOk 4 ⟨503, 504, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_121 :
    m8b_05b_evBoxOk 4 ⟨504, 505, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_122 :
    m8b_05b_evBoxOk 4 ⟨505, 506, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_123 :
    m8b_05b_evBoxOk 4 ⟨506, 507, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_124 :
    m8b_05b_evBoxOk 4 ⟨507, 508, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_125 :
    m8b_05b_evBoxOk 4 ⟨508, 509, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_126 :
    m8b_05b_evBoxOk 4 ⟨509, 510, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_127 :
    m8b_05b_evBoxOk 4 ⟨510, 511, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_128 :
    m8b_05b_evBoxOk 4 ⟨511, 512, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_129 :
    m8b_05b_evBoxOk 4 ⟨512, 513, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_130 :
    m8b_05b_evBoxOk 4 ⟨513, 514, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_131 :
    m8b_05b_evBoxOk 4 ⟨514, 515, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_132 :
    m8b_05b_evBoxOk 4 ⟨515, 516, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_133 :
    m8b_05b_evBoxOk 4 ⟨516, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_134 :
    m8b_05b_evBoxOk 4 ⟨517, 518, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_135 :
    m8b_05b_evBoxOk 4 ⟨518, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_136 :
    m8b_05b_evBoxOk 4 ⟨519, 520, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_137 :
    m8b_05b_evBoxOk 4 ⟨520, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_138 :
    m8b_05b_evBoxOk 4 ⟨521, 522, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_139 :
    m8b_05b_evBoxOk 4 ⟨522, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_140 :
    m8b_05b_evBoxOk 4 ⟨523, 524, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_141 :
    m8b_05b_evBoxOk 4 ⟨524, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_142 :
    m8b_05b_evBoxOk 4 ⟨525, 526, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_143 :
    m8b_05b_evBoxOk 4 ⟨526, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_144 :
    m8b_05b_evBoxOk 4 ⟨527, 528, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_145 :
    m8b_05b_evBoxOk 4 ⟨528, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_146 :
    m8b_05b_evBoxOk 4 ⟨529, 530, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_147 :
    m8b_05b_evBoxOk 4 ⟨530, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_148 :
    m8b_05b_evBoxOk 4 ⟨531, 532, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_149 :
    m8b_05b_evBoxOk 4 ⟨532, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_150 :
    m8b_05b_evBoxOk 4 ⟨533, 534, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_151 :
    m8b_05b_evBoxOk 4 ⟨534, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_152 :
    m8b_05b_evBoxOk 4 ⟨535, 536, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_153 :
    m8b_05b_evBoxOk 4 ⟨268, 269, 32, 20, 8, 2⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_154 :
    m8b_05b_evBoxOk 4 ⟨269, 270, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_155 :
    m8b_05b_evBoxOk 4 ⟨270, 271, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_156 :
    m8b_05b_evBoxOk 4 ⟨271, 272, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_157 :
    m8b_05b_evBoxOk 4 ⟨272, 273, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_158 :
    m8b_05b_evBoxOk 4 ⟨273, 274, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_159 :
    m8b_05b_evBoxOk 4 ⟨274, 275, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_160 :
    m8b_05b_evBoxOk 4 ⟨275, 276, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_161 :
    m8b_05b_evBoxOk 4 ⟨276, 277, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_162 :
    m8b_05b_evBoxOk 4 ⟨277, 278, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_163 :
    m8b_05b_evBoxOk 4 ⟨278, 279, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_164 :
    m8b_05b_evBoxOk 4 ⟨279, 280, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_165 :
    m8b_05b_evBoxOk 4 ⟨280, 281, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_166 :
    m8b_05b_evBoxOk 4 ⟨281, 282, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_167 :
    m8b_05b_evBoxOk 4 ⟨282, 283, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_168 :
    m8b_05b_evBoxOk 4 ⟨283, 284, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_169 :
    m8b_05b_evBoxOk 4 ⟨284, 285, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_170 :
    m8b_05b_evBoxOk 4 ⟨285, 286, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_171 :
    m8b_05b_evBoxOk 4 ⟨286, 287, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_172 :
    m8b_05b_evBoxOk 4 ⟨287, 288, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_173 :
    m8b_05b_evBoxOk 4 ⟨288, 289, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_174 :
    m8b_05b_evBoxOk 4 ⟨289, 290, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_175 :
    m8b_05b_evBoxOk 4 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_176 :
    m8b_05b_evBoxOk 4 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_177 :
    m8b_05b_evBoxOk 4 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_178 :
    m8b_05b_evBoxOk 4 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_179 :
    m8b_05b_evBoxOk 4 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_180 :
    m8b_05b_evBoxOk 4 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_181 :
    m8b_05b_evBoxOk 4 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_182 :
    m8b_05b_evBoxOk 4 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_183 :
    m8b_05b_evBoxOk 4 ⟨298, 299, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_184 :
    m8b_05b_evBoxOk 4 ⟨299, 300, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_185 :
    m8b_05b_evBoxOk 4 ⟨300, 301, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_186 :
    m8b_05b_evBoxOk 4 ⟨301, 302, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_187 :
    m8b_05b_evBoxOk 4 ⟨302, 303, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_188 :
    m8b_05b_evBoxOk 4 ⟨303, 304, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_189 :
    m8b_05b_evBoxOk 4 ⟨304, 305, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_190 :
    m8b_05b_evBoxOk 4 ⟨305, 306, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_191 :
    m8b_05b_evBoxOk 4 ⟨306, 307, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_192 :
    m8b_05b_evBoxOk 4 ⟨307, 308, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_193 :
    m8b_05b_evBoxOk 4 ⟨308, 309, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_194 :
    m8b_05b_evBoxOk 4 ⟨309, 310, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_195 :
    m8b_05b_evBoxOk 4 ⟨310, 311, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_196 :
    m8b_05b_evBoxOk 4 ⟨311, 312, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_197 :
    m8b_05b_evBoxOk 4 ⟨312, 313, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_198 :
    m8b_05b_evBoxOk 4 ⟨313, 314, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_199 :
    m8b_05b_evBoxOk 4 ⟨314, 315, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_200 :
    m8b_05b_evBoxOk 4 ⟨315, 316, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_201 :
    m8b_05b_evBoxOk 4 ⟨316, 317, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_202 :
    m8b_05b_evBoxOk 4 ⟨317, 318, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_203 :
    m8b_05b_evBoxOk 4 ⟨318, 319, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_204 :
    m8b_05b_evBoxOk 4 ⟨319, 320, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_205 :
    m8b_05b_evBoxOk 4 ⟨320, 321, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_206 :
    m8b_05b_evBoxOk 4 ⟨321, 322, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_207 :
    m8b_05b_evBoxOk 4 ⟨322, 323, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_208 :
    m8b_05b_evBoxOk 4 ⟨323, 324, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_209 :
    m8b_05b_evBoxOk 4 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_210 :
    m8b_05b_evBoxOk 4 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_211 :
    m8b_05b_evBoxOk 4 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_212 :
    m8b_05b_evBoxOk 4 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_213 :
    m8b_05b_evBoxOk 4 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_214 :
    m8b_05b_evBoxOk 4 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_215 :
    m8b_05b_evBoxOk 4 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_216 :
    m8b_05b_evBoxOk 4 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_217 :
    m8b_05b_evBoxOk 4 ⟨166, 167, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_218 :
    m8b_05b_evBoxOk 4 ⟨167, 168, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_219 :
    m8b_05b_evBoxOk 4 ⟨168, 169, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_220 :
    m8b_05b_evBoxOk 4 ⟨169, 170, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_221 :
    m8b_05b_evBoxOk 4 ⟨170, 171, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_222 :
    m8b_05b_evBoxOk 4 ⟨171, 172, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_223 :
    m8b_05b_evBoxOk 4 ⟨172, 173, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_224 :
    m8b_05b_evBoxOk 4 ⟨173, 174, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_225 :
    m8b_05b_evBoxOk 4 ⟨174, 175, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_226 :
    m8b_05b_evBoxOk 4 ⟨175, 176, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_227 :
    m8b_05b_evBoxOk 4 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_228 :
    m8b_05b_evBoxOk 4 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_229 :
    m8b_05b_evBoxOk 4 ⟨178, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_230 :
    m8b_05b_evBoxOk 4 ⟨179, 180, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_231 :
    m8b_05b_evBoxOk 4 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_232 :
    m8b_05b_evBoxOk 4 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_233 :
    m8b_05b_evBoxOk 4 ⟨182, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_234 :
    m8b_05b_evBoxOk 4 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_235 :
    m8b_05b_evBoxOk 4 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_236 :
    m8b_05b_evBoxOk 4 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_237 :
    m8b_05b_evBoxOk 4 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_238 :
    m8b_05b_evBoxOk 4 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_239 :
    m8b_05b_evBoxOk 4 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_240 :
    m8b_05b_evBoxOk 4 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_241 :
    m8b_05b_evBoxOk 4 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_242 :
    m8b_05b_evBoxOk 4 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_243 :
    m8b_05b_evBoxOk 4 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_244 :
    m8b_05b_evBoxOk 4 ⟨193, 195, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_245 :
    m8b_05b_evBoxOk 4 ⟨195, 197, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_246 :
    m8b_05b_evBoxOk 4 ⟨197, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_247 :
    m8b_05b_evBoxOk 4 ⟨199, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_248 :
    m8b_05b_evBoxOk 4 ⟨201, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_249 :
    m8b_05b_evBoxOk 4 ⟨203, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_250 :
    m8b_05b_evBoxOk 4 ⟨205, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_251 :
    m8b_05b_evBoxOk 4 ⟨207, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_252 :
    m8b_05b_evBoxOk 4 ⟨209, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_253 :
    m8b_05b_evBoxOk 4 ⟨211, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_254 :
    m8b_05b_evBoxOk 4 ⟨213, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_255 :
    m8b_05b_evBoxOk 4 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_256 :
    m8b_05b_evBoxOk 4 ⟨217, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_257 :
    m8b_05b_evBoxOk 4 ⟨219, 221, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_258 :
    m8b_05b_evBoxOk 4 ⟨221, 223, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_259 :
    m8b_05b_evBoxOk 4 ⟨223, 225, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_260 :
    m8b_05b_evBoxOk 4 ⟨225, 227, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_261 :
    m8b_05b_evBoxOk 4 ⟨227, 229, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_262 :
    m8b_05b_evBoxOk 4 ⟨229, 231, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_263 :
    m8b_05b_evBoxOk 4 ⟨231, 233, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_264 :
    m8b_05b_evBoxOk 4 ⟨233, 235, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_265 :
    m8b_05b_evBoxOk 4 ⟨235, 237, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_266 :
    m8b_05b_evBoxOk 4 ⟨237, 241, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_267 :
    m8b_05b_evBoxOk 4 ⟨241, 245, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_268 :
    m8b_05b_evBoxOk 4 ⟨245, 249, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_269 :
    m8b_05b_evBoxOk 4 ⟨249, 253, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_270 :
    m8b_05b_evBoxOk 4 ⟨253, 257, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_271 :
    m8b_05b_evBoxOk 4 ⟨257, 261, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_272 :
    m8b_05b_evBoxOk 4 ⟨261, 265, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_273 :
    m8b_05b_evBoxOk 4 ⟨265, 269, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_274 :
    m8b_05b_evBoxOk 4 ⟨269, 273, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_275 :
    m8b_05b_evBoxOk 4 ⟨273, 277, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_276 :
    m8b_05b_evBoxOk 4 ⟨277, 281, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_277 :
    m8b_05b_evBoxOk 4 ⟨281, 285, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_278 :
    m8b_05b_evBoxOk 4 ⟨285, 289, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_279 :
    m8b_05b_evBoxOk 4 ⟨289, 293, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_280 :
    m8b_05b_evBoxOk 4 ⟨293, 297, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_281 :
    m8b_05b_evBoxOk 4 ⟨297, 301, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_282 :
    m8b_05b_evBoxOk 4 ⟨301, 305, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_283 :
    m8b_05b_evBoxOk 4 ⟨305, 309, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_284 :
    m8b_05b_evBoxOk 4 ⟨309, 313, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_285 :
    m8b_05b_evBoxOk 4 ⟨313, 317, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_286 :
    m8b_05b_evBoxOk 4 ⟨317, 321, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_287 :
    m8b_05b_evBoxOk 4 ⟨321, 329, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_288 :
    m8b_05b_evBoxOk 4 ⟨329, 337, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_289 :
    m8b_05b_evBoxOk 4 ⟨337, 345, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_290 :
    m8b_05b_evBoxOk 4 ⟨345, 353, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_291 :
    m8b_05b_evBoxOk 4 ⟨353, 361, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_292 :
    m8b_05b_evBoxOk 4 ⟨361, 369, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_293 :
    m8b_05b_evBoxOk 4 ⟨369, 377, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_294 :
    m8b_05b_evBoxOk 4 ⟨377, 385, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_295 :
    m8b_05b_evBoxOk 4 ⟨385, 393, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_296 :
    m8b_05b_evBoxOk 4 ⟨393, 401, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_297 :
    m8b_05b_evBoxOk 4 ⟨401, 409, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_298 :
    m8b_05b_evBoxOk 4 ⟨409, 417, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_299 :
    m8b_05b_evBoxOk 4 ⟨417, 425, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_300 :
    m8b_05b_evBoxOk 4 ⟨425, 433, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_301 :
    m8b_05b_evBoxOk 4 ⟨433, 441, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_302 :
    m8b_05b_evBoxOk 4 ⟨441, 449, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_303 :
    m8b_05b_evBoxOk 4 ⟨449, 457, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_304 :
    m8b_05b_evBoxOk 4 ⟨457, 465, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_305 :
    m8b_05b_evBoxOk 4 ⟨465, 473, 16, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_306 :
    m8b_05b_evBoxOk 4 ⟨473, 481, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_307 :
    m8b_05b_evBoxOk 4 ⟨481, 489, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_308 :
    m8b_05b_evBoxOk 4 ⟨489, 505, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_309 :
    m8b_05b_evBoxOk 4 ⟨505, 521, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_310 :
    m8b_05b_evBoxOk 4 ⟨521, 537, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_311 :
    m8b_05b_evBoxOk 4 ⟨537, 553, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_312 :
    m8b_05b_evBoxOk 4 ⟨553, 569, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_313 :
    m8b_05b_evBoxOk 4 ⟨569, 585, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_314 :
    m8b_05b_evBoxOk 4 ⟨585, 601, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_315 :
    m8b_05b_evBoxOk 4 ⟨601, 617, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_316 :
    m8b_05b_evBoxOk 4 ⟨617, 633, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_317 :
    m8b_05b_evBoxOk 4 ⟨633, 649, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_318 :
    m8b_05b_evBoxOk 4 ⟨649, 665, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_319 :
    m8b_05b_evBoxOk 4 ⟨665, 681, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_320 :
    m8b_05b_evBoxOk 4 ⟨681, 697, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_321 :
    m8b_05b_evBoxOk 4 ⟨697, 713, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_322 :
    m8b_05b_evBoxOk 4 ⟨713, 729, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_323 :
    m8b_05b_evBoxOk 4 ⟨729, 745, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_324 :
    m8b_05b_evBoxOk 4 ⟨745, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8b_05b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_05b_m11 m8b_05b_m12 m8b_05b_m22
      m8b_05b_m11Col m8b_05b_m12Col m8b_05b_m22Col
      m8b_05b_hsI m8b_05b_hσI m8b_05b_heI
      4 48 1
      415 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_05b_m11 m8b_05b_m12 m8b_05b_m22
      m8b_05b_m11Col m8b_05b_m12Col m8b_05b_m22Col
      m8b_05b_hsI m8b_05b_hσI m8b_05b_heI
      4 48 1
      5 1 (m8b_05b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_59 <|
  hr
private theorem m8b_05b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_05b_m11 m8b_05b_m12 m8b_05b_m22
      m8b_05b_m11Col m8b_05b_m12Col m8b_05b_m22Col
      m8b_05b_hsI m8b_05b_hσI m8b_05b_heI
      4 48 1
      503 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_05b_m11 m8b_05b_m12 m8b_05b_m22
      m8b_05b_m11Col m8b_05b_m12Col m8b_05b_m22Col
      m8b_05b_hsI m8b_05b_hσI m8b_05b_heI
      4 48 1
      415 64 (m8b_05b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_119 <|
  hr
private theorem m8b_05b_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_05b_m11 m8b_05b_m12 m8b_05b_m22
      m8b_05b_m11Col m8b_05b_m12Col m8b_05b_m22Col
      m8b_05b_hsI m8b_05b_hσI m8b_05b_heI
      4 48 1
      295 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_05b_m11 m8b_05b_m12 m8b_05b_m22
      m8b_05b_m11Col m8b_05b_m12Col m8b_05b_m22Col
      m8b_05b_hsI m8b_05b_hσI m8b_05b_heI
      4 48 1
      503 64 (m8b_05b_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_179 <|
  hr
private theorem m8b_05b_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_05b_m11 m8b_05b_m12 m8b_05b_m22
      m8b_05b_m11Col m8b_05b_m12Col m8b_05b_m22Col
      m8b_05b_hsI m8b_05b_hσI m8b_05b_heI
      4 48 1
      189 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_05b_m11 m8b_05b_m12 m8b_05b_m22
      m8b_05b_m11Col m8b_05b_m12Col m8b_05b_m22Col
      m8b_05b_hsI m8b_05b_hσI m8b_05b_heI
      4 48 1
      295 32 (m8b_05b_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_239 <|
  hr
private theorem m8b_05b_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_05b_m11 m8b_05b_m12 m8b_05b_m22
      m8b_05b_m11Col m8b_05b_m12Col m8b_05b_m22Col
      m8b_05b_hsI m8b_05b_hσI m8b_05b_heI
      4 48 1
      425 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_05b_m11 m8b_05b_m12 m8b_05b_m22
      m8b_05b_m11Col m8b_05b_m12Col m8b_05b_m22Col
      m8b_05b_hsI m8b_05b_hσI m8b_05b_heI
      4 48 1
      189 16 (m8b_05b_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_299 <|
  hr
private theorem m8b_05b_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_05b_m11 m8b_05b_m12 m8b_05b_m22
      m8b_05b_m11Col m8b_05b_m12Col m8b_05b_m22Col
      m8b_05b_hsI m8b_05b_hσI m8b_05b_heI
      4 48 1
      425 16 m8b_05b_ev4_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_05b_ev4_324 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8b_05b_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_05b_m11 m8b_05b_m12 m8b_05b_m22
      m8b_05b_m11Col m8b_05b_m12Col m8b_05b_m22Col
      m8b_05b_hsI m8b_05b_hσI m8b_05b_heI
      4 48 1
      5 1 m8b_05b_ev4_boxes = true :=
  m8b_05b_ev4_ok_s0 <|
  m8b_05b_ev4_ok_s1 <|
  m8b_05b_ev4_ok_s2 <|
  m8b_05b_ev4_ok_s3 <|
  m8b_05b_ev4_ok_s4 <|
  m8b_05b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
