/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B02baCore

/-!
# Mixed Even Chunk 2 for `[0.515,0.516]x[1.2925,1.29375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m8b_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_02ba_ev4_0 :
    m8b_02ba_evBoxOk 4 ⟨320, 321, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_1 :
    m8b_02ba_evBoxOk 4 ⟨321, 322, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_2 :
    m8b_02ba_evBoxOk 4 ⟨322, 323, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_3 :
    m8b_02ba_evBoxOk 4 ⟨323, 324, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_4 :
    m8b_02ba_evBoxOk 4 ⟨324, 325, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_5 :
    m8b_02ba_evBoxOk 4 ⟨325, 326, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_6 :
    m8b_02ba_evBoxOk 4 ⟨326, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_7 :
    m8b_02ba_evBoxOk 4 ⟨327, 328, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_8 :
    m8b_02ba_evBoxOk 4 ⟨328, 329, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_9 :
    m8b_02ba_evBoxOk 4 ⟨329, 330, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_10 :
    m8b_02ba_evBoxOk 4 ⟨330, 331, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_11 :
    m8b_02ba_evBoxOk 4 ⟨331, 332, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_12 :
    m8b_02ba_evBoxOk 4 ⟨332, 333, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_13 :
    m8b_02ba_evBoxOk 4 ⟨333, 334, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_14 :
    m8b_02ba_evBoxOk 4 ⟨334, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_15 :
    m8b_02ba_evBoxOk 4 ⟨335, 336, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_16 :
    m8b_02ba_evBoxOk 4 ⟨336, 337, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_17 :
    m8b_02ba_evBoxOk 4 ⟨337, 338, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_18 :
    m8b_02ba_evBoxOk 4 ⟨338, 339, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_19 :
    m8b_02ba_evBoxOk 4 ⟨339, 340, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_20 :
    m8b_02ba_evBoxOk 4 ⟨340, 341, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_21 :
    m8b_02ba_evBoxOk 4 ⟨341, 342, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_22 :
    m8b_02ba_evBoxOk 4 ⟨342, 343, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_23 :
    m8b_02ba_evBoxOk 4 ⟨343, 345, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_24 :
    m8b_02ba_evBoxOk 4 ⟨345, 347, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_25 :
    m8b_02ba_evBoxOk 4 ⟨347, 349, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_26 :
    m8b_02ba_evBoxOk 4 ⟨349, 351, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_27 :
    m8b_02ba_evBoxOk 4 ⟨351, 353, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_28 :
    m8b_02ba_evBoxOk 4 ⟨353, 355, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_29 :
    m8b_02ba_evBoxOk 4 ⟨355, 357, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_30 :
    m8b_02ba_evBoxOk 4 ⟨357, 359, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_31 :
    m8b_02ba_evBoxOk 4 ⟨359, 361, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_32 :
    m8b_02ba_evBoxOk 4 ⟨361, 363, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_33 :
    m8b_02ba_evBoxOk 4 ⟨363, 365, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_34 :
    m8b_02ba_evBoxOk 4 ⟨365, 367, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_35 :
    m8b_02ba_evBoxOk 4 ⟨367, 369, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_36 :
    m8b_02ba_evBoxOk 4 ⟨369, 371, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_37 :
    m8b_02ba_evBoxOk 4 ⟨371, 373, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_38 :
    m8b_02ba_evBoxOk 4 ⟨373, 375, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_39 :
    m8b_02ba_evBoxOk 4 ⟨375, 377, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_40 :
    m8b_02ba_evBoxOk 4 ⟨377, 379, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_41 :
    m8b_02ba_evBoxOk 4 ⟨379, 381, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_42 :
    m8b_02ba_evBoxOk 4 ⟨381, 383, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_43 :
    m8b_02ba_evBoxOk 4 ⟨383, 385, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_44 :
    m8b_02ba_evBoxOk 4 ⟨385, 387, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_45 :
    m8b_02ba_evBoxOk 4 ⟨387, 389, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_46 :
    m8b_02ba_evBoxOk 4 ⟨389, 391, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_47 :
    m8b_02ba_evBoxOk 4 ⟨391, 393, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_48 :
    m8b_02ba_evBoxOk 4 ⟨393, 395, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_49 :
    m8b_02ba_evBoxOk 4 ⟨395, 397, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_50 :
    m8b_02ba_evBoxOk 4 ⟨397, 399, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_51 :
    m8b_02ba_evBoxOk 4 ⟨399, 401, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_52 :
    m8b_02ba_evBoxOk 4 ⟨401, 403, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_53 :
    m8b_02ba_evBoxOk 4 ⟨403, 405, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_54 :
    m8b_02ba_evBoxOk 4 ⟨405, 407, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_55 :
    m8b_02ba_evBoxOk 4 ⟨407, 409, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_56 :
    m8b_02ba_evBoxOk 4 ⟨409, 411, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_57 :
    m8b_02ba_evBoxOk 4 ⟨411, 413, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_58 :
    m8b_02ba_evBoxOk 4 ⟨413, 415, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_59 :
    m8b_02ba_evBoxOk 4 ⟨415, 417, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_60 :
    m8b_02ba_evBoxOk 4 ⟨417, 419, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_61 :
    m8b_02ba_evBoxOk 4 ⟨419, 421, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_62 :
    m8b_02ba_evBoxOk 4 ⟨421, 423, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_63 :
    m8b_02ba_evBoxOk 4 ⟨423, 425, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_64 :
    m8b_02ba_evBoxOk 4 ⟨425, 427, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_65 :
    m8b_02ba_evBoxOk 4 ⟨427, 429, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_66 :
    m8b_02ba_evBoxOk 4 ⟨429, 431, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_67 :
    m8b_02ba_evBoxOk 4 ⟨431, 433, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_68 :
    m8b_02ba_evBoxOk 4 ⟨433, 435, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_69 :
    m8b_02ba_evBoxOk 4 ⟨435, 437, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_70 :
    m8b_02ba_evBoxOk 4 ⟨437, 439, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_71 :
    m8b_02ba_evBoxOk 4 ⟨439, 441, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_72 :
    m8b_02ba_evBoxOk 4 ⟨441, 443, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_73 :
    m8b_02ba_evBoxOk 4 ⟨443, 445, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_74 :
    m8b_02ba_evBoxOk 4 ⟨445, 447, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_75 :
    m8b_02ba_evBoxOk 4 ⟨447, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_76 :
    m8b_02ba_evBoxOk 4 ⟨449, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_77 :
    m8b_02ba_evBoxOk 4 ⟨451, 453, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_78 :
    m8b_02ba_evBoxOk 4 ⟨453, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_79 :
    m8b_02ba_evBoxOk 4 ⟨455, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_80 :
    m8b_02ba_evBoxOk 4 ⟨457, 459, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_81 :
    m8b_02ba_evBoxOk 4 ⟨459, 461, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_82 :
    m8b_02ba_evBoxOk 4 ⟨461, 463, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_83 :
    m8b_02ba_evBoxOk 4 ⟨463, 465, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_84 :
    m8b_02ba_evBoxOk 4 ⟨465, 467, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_85 :
    m8b_02ba_evBoxOk 4 ⟨467, 469, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_86 :
    m8b_02ba_evBoxOk 4 ⟨469, 471, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_87 :
    m8b_02ba_evBoxOk 4 ⟨471, 473, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_88 :
    m8b_02ba_evBoxOk 4 ⟨473, 475, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_89 :
    m8b_02ba_evBoxOk 4 ⟨475, 477, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_90 :
    m8b_02ba_evBoxOk 4 ⟨477, 479, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_91 :
    m8b_02ba_evBoxOk 4 ⟨479, 481, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_92 :
    m8b_02ba_evBoxOk 4 ⟨481, 483, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_93 :
    m8b_02ba_evBoxOk 4 ⟨483, 485, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_94 :
    m8b_02ba_evBoxOk 4 ⟨485, 487, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_95 :
    m8b_02ba_evBoxOk 4 ⟨487, 489, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_96 :
    m8b_02ba_evBoxOk 4 ⟨489, 491, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_97 :
    m8b_02ba_evBoxOk 4 ⟨491, 493, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_98 :
    m8b_02ba_evBoxOk 4 ⟨493, 495, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_99 :
    m8b_02ba_evBoxOk 4 ⟨495, 497, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_100 :
    m8b_02ba_evBoxOk 4 ⟨497, 499, 64, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_101 :
    m8b_02ba_evBoxOk 4 ⟨499, 500, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_102 :
    m8b_02ba_evBoxOk 4 ⟨500, 501, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_103 :
    m8b_02ba_evBoxOk 4 ⟨501, 502, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_104 :
    m8b_02ba_evBoxOk 4 ⟨502, 503, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_105 :
    m8b_02ba_evBoxOk 4 ⟨503, 504, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_106 :
    m8b_02ba_evBoxOk 4 ⟨504, 505, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_107 :
    m8b_02ba_evBoxOk 4 ⟨505, 506, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_108 :
    m8b_02ba_evBoxOk 4 ⟨506, 507, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_109 :
    m8b_02ba_evBoxOk 4 ⟨507, 508, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_110 :
    m8b_02ba_evBoxOk 4 ⟨508, 509, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_111 :
    m8b_02ba_evBoxOk 4 ⟨509, 510, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_112 :
    m8b_02ba_evBoxOk 4 ⟨510, 511, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_113 :
    m8b_02ba_evBoxOk 4 ⟨511, 512, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_114 :
    m8b_02ba_evBoxOk 4 ⟨512, 513, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_115 :
    m8b_02ba_evBoxOk 4 ⟨513, 515, 64, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_116 :
    m8b_02ba_evBoxOk 4 ⟨515, 517, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_117 :
    m8b_02ba_evBoxOk 4 ⟨517, 519, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_118 :
    m8b_02ba_evBoxOk 4 ⟨519, 521, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_119 :
    m8b_02ba_evBoxOk 4 ⟨521, 523, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_120 :
    m8b_02ba_evBoxOk 4 ⟨523, 525, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_121 :
    m8b_02ba_evBoxOk 4 ⟨525, 527, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_122 :
    m8b_02ba_evBoxOk 4 ⟨527, 529, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_123 :
    m8b_02ba_evBoxOk 4 ⟨529, 531, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_124 :
    m8b_02ba_evBoxOk 4 ⟨531, 533, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_125 :
    m8b_02ba_evBoxOk 4 ⟨533, 535, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_126 :
    m8b_02ba_evBoxOk 4 ⟨535, 537, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_127 :
    m8b_02ba_evBoxOk 4 ⟨537, 539, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_128 :
    m8b_02ba_evBoxOk 4 ⟨539, 541, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_129 :
    m8b_02ba_evBoxOk 4 ⟨541, 543, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_130 :
    m8b_02ba_evBoxOk 4 ⟨543, 545, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_131 :
    m8b_02ba_evBoxOk 4 ⟨545, 547, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_132 :
    m8b_02ba_evBoxOk 4 ⟨547, 549, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_133 :
    m8b_02ba_evBoxOk 4 ⟨549, 551, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_134 :
    m8b_02ba_evBoxOk 4 ⟨551, 553, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_135 :
    m8b_02ba_evBoxOk 4 ⟨553, 555, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_136 :
    m8b_02ba_evBoxOk 4 ⟨555, 557, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_137 :
    m8b_02ba_evBoxOk 4 ⟨557, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_138 :
    m8b_02ba_evBoxOk 4 ⟨559, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_139 :
    m8b_02ba_evBoxOk 4 ⟨561, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_140 :
    m8b_02ba_evBoxOk 4 ⟨563, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_141 :
    m8b_02ba_evBoxOk 4 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_142 :
    m8b_02ba_evBoxOk 4 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_143 :
    m8b_02ba_evBoxOk 4 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_144 :
    m8b_02ba_evBoxOk 4 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_145 :
    m8b_02ba_evBoxOk 4 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_146 :
    m8b_02ba_evBoxOk 4 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_147 :
    m8b_02ba_evBoxOk 4 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_148 :
    m8b_02ba_evBoxOk 4 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_149 :
    m8b_02ba_evBoxOk 4 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_150 :
    m8b_02ba_evBoxOk 4 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_151 :
    m8b_02ba_evBoxOk 4 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_152 :
    m8b_02ba_evBoxOk 4 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_153 :
    m8b_02ba_evBoxOk 4 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_154 :
    m8b_02ba_evBoxOk 4 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_155 :
    m8b_02ba_evBoxOk 4 ⟨593, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_156 :
    m8b_02ba_evBoxOk 4 ⟨595, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_157 :
    m8b_02ba_evBoxOk 4 ⟨597, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_158 :
    m8b_02ba_evBoxOk 4 ⟨599, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_159 :
    m8b_02ba_evBoxOk 4 ⟨601, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_160 :
    m8b_02ba_evBoxOk 4 ⟨603, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_161 :
    m8b_02ba_evBoxOk 4 ⟨605, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_162 :
    m8b_02ba_evBoxOk 4 ⟨607, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_163 :
    m8b_02ba_evBoxOk 4 ⟨609, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_164 :
    m8b_02ba_evBoxOk 4 ⟨611, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_165 :
    m8b_02ba_evBoxOk 4 ⟨613, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_166 :
    m8b_02ba_evBoxOk 4 ⟨615, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_167 :
    m8b_02ba_evBoxOk 4 ⟨617, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_168 :
    m8b_02ba_evBoxOk 4 ⟨619, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_169 :
    m8b_02ba_evBoxOk 4 ⟨621, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_170 :
    m8b_02ba_evBoxOk 4 ⟨623, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_171 :
    m8b_02ba_evBoxOk 4 ⟨625, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_172 :
    m8b_02ba_evBoxOk 4 ⟨627, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_173 :
    m8b_02ba_evBoxOk 4 ⟨629, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_174 :
    m8b_02ba_evBoxOk 4 ⟨631, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_175 :
    m8b_02ba_evBoxOk 4 ⟨633, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_176 :
    m8b_02ba_evBoxOk 4 ⟨635, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_177 :
    m8b_02ba_evBoxOk 4 ⟨637, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_178 :
    m8b_02ba_evBoxOk 4 ⟨639, 641, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_179 :
    m8b_02ba_evBoxOk 4 ⟨641, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_180 :
    m8b_02ba_evBoxOk 4 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_181 :
    m8b_02ba_evBoxOk 4 ⟨645, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_182 :
    m8b_02ba_evBoxOk 4 ⟨647, 649, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_183 :
    m8b_02ba_evBoxOk 4 ⟨649, 653, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_184 :
    m8b_02ba_evBoxOk 4 ⟨653, 657, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_185 :
    m8b_02ba_evBoxOk 4 ⟨657, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_186 :
    m8b_02ba_evBoxOk 4 ⟨661, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_187 :
    m8b_02ba_evBoxOk 4 ⟨665, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_188 :
    m8b_02ba_evBoxOk 4 ⟨669, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_189 :
    m8b_02ba_evBoxOk 4 ⟨673, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_190 :
    m8b_02ba_evBoxOk 4 ⟨677, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_191 :
    m8b_02ba_evBoxOk 4 ⟨681, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_192 :
    m8b_02ba_evBoxOk 4 ⟨685, 689, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_193 :
    m8b_02ba_evBoxOk 4 ⟨689, 693, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_194 :
    m8b_02ba_evBoxOk 4 ⟨693, 697, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_195 :
    m8b_02ba_evBoxOk 4 ⟨697, 701, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_196 :
    m8b_02ba_evBoxOk 4 ⟨701, 705, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_197 :
    m8b_02ba_evBoxOk 4 ⟨705, 709, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_198 :
    m8b_02ba_evBoxOk 4 ⟨709, 713, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_199 :
    m8b_02ba_evBoxOk 4 ⟨713, 717, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_200 :
    m8b_02ba_evBoxOk 4 ⟨717, 721, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_201 :
    m8b_02ba_evBoxOk 4 ⟨721, 725, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_202 :
    m8b_02ba_evBoxOk 4 ⟨725, 729, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_203 :
    m8b_02ba_evBoxOk 4 ⟨729, 733, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_204 :
    m8b_02ba_evBoxOk 4 ⟨733, 737, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_205 :
    m8b_02ba_evBoxOk 4 ⟨737, 741, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_206 :
    m8b_02ba_evBoxOk 4 ⟨741, 745, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_207 :
    m8b_02ba_evBoxOk 4 ⟨745, 749, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_208 :
    m8b_02ba_evBoxOk 4 ⟨749, 753, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_209 :
    m8b_02ba_evBoxOk 4 ⟨753, 757, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_210 :
    m8b_02ba_evBoxOk 4 ⟨757, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_211 :
    m8b_02ba_evBoxOk 4 ⟨761, 769, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_212 :
    m8b_02ba_evBoxOk 4 ⟨769, 777, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_213 :
    m8b_02ba_evBoxOk 4 ⟨777, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_214 :
    m8b_02ba_evBoxOk 4 ⟨785, 793, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_215 :
    m8b_02ba_evBoxOk 4 ⟨793, 801, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_216 :
    m8b_02ba_evBoxOk 4 ⟨801, 809, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_217 :
    m8b_02ba_evBoxOk 4 ⟨809, 817, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_218 :
    m8b_02ba_evBoxOk 4 ⟨817, 825, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_219 :
    m8b_02ba_evBoxOk 4 ⟨825, 833, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_220 :
    m8b_02ba_evBoxOk 4 ⟨833, 841, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_221 :
    m8b_02ba_evBoxOk 4 ⟨841, 849, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_222 :
    m8b_02ba_evBoxOk 4 ⟨849, 857, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_223 :
    m8b_02ba_evBoxOk 4 ⟨857, 865, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_224 :
    m8b_02ba_evBoxOk 4 ⟨865, 873, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_225 :
    m8b_02ba_evBoxOk 4 ⟨873, 881, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_226 :
    m8b_02ba_evBoxOk 4 ⟨881, 889, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_227 :
    m8b_02ba_evBoxOk 4 ⟨889, 897, 64, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_228 :
    m8b_02ba_evBoxOk 4 ⟨897, 905, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_229 :
    m8b_02ba_evBoxOk 4 ⟨905, 913, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_230 :
    m8b_02ba_evBoxOk 4 ⟨913, 921, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_231 :
    m8b_02ba_evBoxOk 4 ⟨921, 929, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_232 :
    m8b_02ba_evBoxOk 4 ⟨929, 937, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_233 :
    m8b_02ba_evBoxOk 4 ⟨937, 945, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_234 :
    m8b_02ba_evBoxOk 4 ⟨945, 961, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_235 :
    m8b_02ba_evBoxOk 4 ⟨961, 977, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_236 :
    m8b_02ba_evBoxOk 4 ⟨977, 993, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_237 :
    m8b_02ba_evBoxOk 4 ⟨993, 1009, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_238 :
    m8b_02ba_evBoxOk 4 ⟨1009, 1025, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_239 :
    m8b_02ba_evBoxOk 4 ⟨1025, 1041, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_240 :
    m8b_02ba_evBoxOk 4 ⟨1041, 1057, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_241 :
    m8b_02ba_evBoxOk 4 ⟨1057, 1073, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_242 :
    m8b_02ba_evBoxOk 4 ⟨1073, 1089, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_243 :
    m8b_02ba_evBoxOk 4 ⟨1089, 1105, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_244 :
    m8b_02ba_evBoxOk 4 ⟨1105, 1121, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_245 :
    m8b_02ba_evBoxOk 4 ⟨1121, 1137, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_246 :
    m8b_02ba_evBoxOk 4 ⟨1137, 1153, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_247 :
    m8b_02ba_evBoxOk 4 ⟨1153, 1169, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_248 :
    m8b_02ba_evBoxOk 4 ⟨1169, 1185, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_249 :
    m8b_02ba_evBoxOk 4 ⟨1185, 1201, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_250 :
    m8b_02ba_evBoxOk 4 ⟨1201, 1217, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_251 :
    m8b_02ba_evBoxOk 4 ⟨1217, 1233, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_252 :
    m8b_02ba_evBoxOk 4 ⟨1233, 1249, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_253 :
    m8b_02ba_evBoxOk 4 ⟨1249, 1265, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_254 :
    m8b_02ba_evBoxOk 4 ⟨1265, 1281, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_255 :
    m8b_02ba_evBoxOk 4 ⟨1281, 1313, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_256 :
    m8b_02ba_evBoxOk 4 ⟨1313, 1345, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_257 :
    m8b_02ba_evBoxOk 4 ⟨1345, 1377, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_258 :
    m8b_02ba_evBoxOk 4 ⟨1377, 1409, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_259 :
    m8b_02ba_evBoxOk 4 ⟨1409, 1441, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_260 :
    m8b_02ba_evBoxOk 4 ⟨1441, 1473, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_261 :
    m8b_02ba_evBoxOk 4 ⟨1473, 1505, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_262 :
    m8b_02ba_evBoxOk 4 ⟨1505, 1537, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_263 :
    m8b_02ba_evBoxOk 4 ⟨1537, 1569, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_264 :
    m8b_02ba_evBoxOk 4 ⟨1569, 1601, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_265 :
    m8b_02ba_evBoxOk 4 ⟨1601, 1633, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_266 :
    m8b_02ba_evBoxOk 4 ⟨1633, 1665, 64, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_267 :
    m8b_02ba_evBoxOk 4 ⟨1665, 1697, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_268 :
    m8b_02ba_evBoxOk 4 ⟨1697, 1729, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_269 :
    m8b_02ba_evBoxOk 4 ⟨1729, 1761, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_270 :
    m8b_02ba_evBoxOk 4 ⟨1761, 1793, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_271 :
    m8b_02ba_evBoxOk 4 ⟨1793, 1825, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_272 :
    m8b_02ba_evBoxOk 4 ⟨1825, 1857, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_273 :
    m8b_02ba_evBoxOk 4 ⟨1857, 1889, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_274 :
    m8b_02ba_evBoxOk 4 ⟨1889, 1921, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_275 :
    m8b_02ba_evBoxOk 4 ⟨1921, 1953, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_276 :
    m8b_02ba_evBoxOk 4 ⟨1953, 2017, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_277 :
    m8b_02ba_evBoxOk 4 ⟨2017, 2081, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_278 :
    m8b_02ba_evBoxOk 4 ⟨2081, 2145, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_279 :
    m8b_02ba_evBoxOk 4 ⟨2145, 2209, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_280 :
    m8b_02ba_evBoxOk 4 ⟨2209, 2273, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_281 :
    m8b_02ba_evBoxOk 4 ⟨2273, 2337, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_282 :
    m8b_02ba_evBoxOk 4 ⟨2337, 2401, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_283 :
    m8b_02ba_evBoxOk 4 ⟨2401, 2465, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_284 :
    m8b_02ba_evBoxOk 4 ⟨2465, 2529, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_285 :
    m8b_02ba_evBoxOk 4 ⟨2529, 2593, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_286 :
    m8b_02ba_evBoxOk 4 ⟨2593, 2657, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_287 :
    m8b_02ba_evBoxOk 4 ⟨2657, 2721, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_288 :
    m8b_02ba_evBoxOk 4 ⟨2721, 2785, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_289 :
    m8b_02ba_evBoxOk 4 ⟨2785, 2849, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_290 :
    m8b_02ba_evBoxOk 4 ⟨2849, 2913, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_291 :
    m8b_02ba_evBoxOk 4 ⟨2913, 2977, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_292 :
    m8b_02ba_evBoxOk 4 ⟨2977, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8b_02ba_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_02ba_m11 m8b_02ba_m12 m8b_02ba_m22
      m8b_02ba_m11Col m8b_02ba_m12Col m8b_02ba_m22Col
      m8b_02ba_hsI m8b_02ba_hσI m8b_02ba_heI
      4 48 1
      417 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_02ba_m11 m8b_02ba_m12 m8b_02ba_m22
      m8b_02ba_m11Col m8b_02ba_m12Col m8b_02ba_m22Col
      m8b_02ba_hsI m8b_02ba_hσI m8b_02ba_heI
      4 48 1
      5 1 (m8b_02ba_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_59 <|
  hr
private theorem m8b_02ba_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_02ba_m11 m8b_02ba_m12 m8b_02ba_m22
      m8b_02ba_m11Col m8b_02ba_m12Col m8b_02ba_m22Col
      m8b_02ba_hsI m8b_02ba_hσI m8b_02ba_heI
      4 48 1
      523 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_02ba_m11 m8b_02ba_m12 m8b_02ba_m22
      m8b_02ba_m11Col m8b_02ba_m12Col m8b_02ba_m22Col
      m8b_02ba_hsI m8b_02ba_hσI m8b_02ba_heI
      4 48 1
      417 64 (m8b_02ba_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_119 <|
  hr
private theorem m8b_02ba_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_02ba_m11 m8b_02ba_m12 m8b_02ba_m22
      m8b_02ba_m11Col m8b_02ba_m12Col m8b_02ba_m22Col
      m8b_02ba_hsI m8b_02ba_hσI m8b_02ba_heI
      4 48 1
      643 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_02ba_m11 m8b_02ba_m12 m8b_02ba_m22
      m8b_02ba_m11Col m8b_02ba_m12Col m8b_02ba_m22Col
      m8b_02ba_hsI m8b_02ba_hσI m8b_02ba_heI
      4 48 1
      523 64 (m8b_02ba_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_179 <|
  hr
private theorem m8b_02ba_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_02ba_m11 m8b_02ba_m12 m8b_02ba_m22
      m8b_02ba_m11Col m8b_02ba_m12Col m8b_02ba_m22Col
      m8b_02ba_hsI m8b_02ba_hσI m8b_02ba_heI
      4 48 1
      1041 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_02ba_m11 m8b_02ba_m12 m8b_02ba_m22
      m8b_02ba_m11Col m8b_02ba_m12Col m8b_02ba_m22Col
      m8b_02ba_hsI m8b_02ba_hσI m8b_02ba_heI
      4 48 1
      643 64 (m8b_02ba_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_239 <|
  hr
private theorem m8b_02ba_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_02ba_m11 m8b_02ba_m12 m8b_02ba_m22
      m8b_02ba_m11Col m8b_02ba_m12Col m8b_02ba_m22Col
      m8b_02ba_hsI m8b_02ba_hσI m8b_02ba_heI
      4 48 1
      1041 64 m8b_02ba_ev4_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_02ba_ev4_292 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8b_02ba_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_02ba_m11 m8b_02ba_m12 m8b_02ba_m22
      m8b_02ba_m11Col m8b_02ba_m12Col m8b_02ba_m22Col
      m8b_02ba_hsI m8b_02ba_hσI m8b_02ba_heI
      4 48 1
      5 1 m8b_02ba_ev4_boxes = true :=
  m8b_02ba_ev4_ok_s0 <|
  m8b_02ba_ev4_ok_s1 <|
  m8b_02ba_ev4_ok_s2 <|
  m8b_02ba_ev4_ok_s3 <|
  m8b_02ba_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
