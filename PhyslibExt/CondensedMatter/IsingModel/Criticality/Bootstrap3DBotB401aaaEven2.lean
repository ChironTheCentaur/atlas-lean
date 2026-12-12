/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB401aaaCore

/-!
# Mixed Even Chunk 2 for `[0.517,0.5177]x[1.325,1.32625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b4_01aaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_01aaa_ev4_0 :
    b4_01aaa_evBoxOk 4 ⟨320, 321, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_1 :
    b4_01aaa_evBoxOk 4 ⟨321, 322, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_2 :
    b4_01aaa_evBoxOk 4 ⟨322, 323, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_3 :
    b4_01aaa_evBoxOk 4 ⟨323, 324, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_4 :
    b4_01aaa_evBoxOk 4 ⟨324, 325, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_5 :
    b4_01aaa_evBoxOk 4 ⟨325, 326, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_6 :
    b4_01aaa_evBoxOk 4 ⟨326, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_7 :
    b4_01aaa_evBoxOk 4 ⟨327, 328, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_8 :
    b4_01aaa_evBoxOk 4 ⟨328, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_9 :
    b4_01aaa_evBoxOk 4 ⟨329, 330, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_10 :
    b4_01aaa_evBoxOk 4 ⟨330, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_11 :
    b4_01aaa_evBoxOk 4 ⟨331, 332, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_12 :
    b4_01aaa_evBoxOk 4 ⟨332, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_13 :
    b4_01aaa_evBoxOk 4 ⟨333, 334, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_14 :
    b4_01aaa_evBoxOk 4 ⟨334, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_15 :
    b4_01aaa_evBoxOk 4 ⟨335, 336, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_16 :
    b4_01aaa_evBoxOk 4 ⟨336, 337, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_17 :
    b4_01aaa_evBoxOk 4 ⟨337, 338, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_18 :
    b4_01aaa_evBoxOk 4 ⟨338, 339, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_19 :
    b4_01aaa_evBoxOk 4 ⟨339, 340, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_20 :
    b4_01aaa_evBoxOk 4 ⟨340, 341, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_21 :
    b4_01aaa_evBoxOk 4 ⟨341, 342, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_22 :
    b4_01aaa_evBoxOk 4 ⟨342, 343, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_23 :
    b4_01aaa_evBoxOk 4 ⟨343, 344, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_24 :
    b4_01aaa_evBoxOk 4 ⟨344, 345, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_25 :
    b4_01aaa_evBoxOk 4 ⟨345, 347, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_26 :
    b4_01aaa_evBoxOk 4 ⟨347, 349, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_27 :
    b4_01aaa_evBoxOk 4 ⟨349, 351, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_28 :
    b4_01aaa_evBoxOk 4 ⟨351, 353, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_29 :
    b4_01aaa_evBoxOk 4 ⟨353, 355, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_30 :
    b4_01aaa_evBoxOk 4 ⟨355, 357, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_31 :
    b4_01aaa_evBoxOk 4 ⟨357, 359, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_32 :
    b4_01aaa_evBoxOk 4 ⟨359, 361, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_33 :
    b4_01aaa_evBoxOk 4 ⟨361, 363, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_34 :
    b4_01aaa_evBoxOk 4 ⟨363, 365, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_35 :
    b4_01aaa_evBoxOk 4 ⟨365, 367, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_36 :
    b4_01aaa_evBoxOk 4 ⟨367, 369, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_37 :
    b4_01aaa_evBoxOk 4 ⟨369, 371, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_38 :
    b4_01aaa_evBoxOk 4 ⟨371, 373, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_39 :
    b4_01aaa_evBoxOk 4 ⟨373, 375, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_40 :
    b4_01aaa_evBoxOk 4 ⟨375, 377, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_41 :
    b4_01aaa_evBoxOk 4 ⟨377, 379, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_42 :
    b4_01aaa_evBoxOk 4 ⟨379, 381, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_43 :
    b4_01aaa_evBoxOk 4 ⟨381, 383, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_44 :
    b4_01aaa_evBoxOk 4 ⟨383, 385, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_45 :
    b4_01aaa_evBoxOk 4 ⟨385, 387, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_46 :
    b4_01aaa_evBoxOk 4 ⟨387, 389, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_47 :
    b4_01aaa_evBoxOk 4 ⟨389, 391, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_48 :
    b4_01aaa_evBoxOk 4 ⟨391, 393, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_49 :
    b4_01aaa_evBoxOk 4 ⟨393, 395, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_50 :
    b4_01aaa_evBoxOk 4 ⟨395, 397, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_51 :
    b4_01aaa_evBoxOk 4 ⟨397, 399, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_52 :
    b4_01aaa_evBoxOk 4 ⟨399, 401, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_53 :
    b4_01aaa_evBoxOk 4 ⟨401, 403, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_54 :
    b4_01aaa_evBoxOk 4 ⟨403, 405, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_55 :
    b4_01aaa_evBoxOk 4 ⟨405, 407, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_56 :
    b4_01aaa_evBoxOk 4 ⟨407, 409, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_57 :
    b4_01aaa_evBoxOk 4 ⟨409, 411, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_58 :
    b4_01aaa_evBoxOk 4 ⟨411, 413, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_59 :
    b4_01aaa_evBoxOk 4 ⟨413, 415, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_60 :
    b4_01aaa_evBoxOk 4 ⟨415, 417, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_61 :
    b4_01aaa_evBoxOk 4 ⟨417, 419, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_62 :
    b4_01aaa_evBoxOk 4 ⟨419, 421, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_63 :
    b4_01aaa_evBoxOk 4 ⟨421, 423, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_64 :
    b4_01aaa_evBoxOk 4 ⟨423, 425, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_65 :
    b4_01aaa_evBoxOk 4 ⟨425, 427, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_66 :
    b4_01aaa_evBoxOk 4 ⟨427, 429, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_67 :
    b4_01aaa_evBoxOk 4 ⟨429, 431, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_68 :
    b4_01aaa_evBoxOk 4 ⟨431, 433, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_69 :
    b4_01aaa_evBoxOk 4 ⟨433, 435, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_70 :
    b4_01aaa_evBoxOk 4 ⟨435, 437, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_71 :
    b4_01aaa_evBoxOk 4 ⟨437, 439, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_72 :
    b4_01aaa_evBoxOk 4 ⟨439, 441, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_73 :
    b4_01aaa_evBoxOk 4 ⟨441, 443, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_74 :
    b4_01aaa_evBoxOk 4 ⟨443, 445, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_75 :
    b4_01aaa_evBoxOk 4 ⟨445, 447, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_76 :
    b4_01aaa_evBoxOk 4 ⟨447, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_77 :
    b4_01aaa_evBoxOk 4 ⟨449, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_78 :
    b4_01aaa_evBoxOk 4 ⟨451, 453, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_79 :
    b4_01aaa_evBoxOk 4 ⟨453, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_80 :
    b4_01aaa_evBoxOk 4 ⟨455, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_81 :
    b4_01aaa_evBoxOk 4 ⟨457, 459, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_82 :
    b4_01aaa_evBoxOk 4 ⟨459, 461, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_83 :
    b4_01aaa_evBoxOk 4 ⟨461, 463, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_84 :
    b4_01aaa_evBoxOk 4 ⟨463, 465, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_85 :
    b4_01aaa_evBoxOk 4 ⟨465, 467, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_86 :
    b4_01aaa_evBoxOk 4 ⟨467, 469, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_87 :
    b4_01aaa_evBoxOk 4 ⟨469, 471, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_88 :
    b4_01aaa_evBoxOk 4 ⟨471, 473, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_89 :
    b4_01aaa_evBoxOk 4 ⟨473, 475, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_90 :
    b4_01aaa_evBoxOk 4 ⟨475, 477, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_91 :
    b4_01aaa_evBoxOk 4 ⟨477, 479, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_92 :
    b4_01aaa_evBoxOk 4 ⟨479, 480, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_93 :
    b4_01aaa_evBoxOk 4 ⟨480, 481, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_94 :
    b4_01aaa_evBoxOk 4 ⟨481, 482, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_95 :
    b4_01aaa_evBoxOk 4 ⟨482, 483, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_96 :
    b4_01aaa_evBoxOk 4 ⟨483, 484, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_97 :
    b4_01aaa_evBoxOk 4 ⟨484, 485, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_98 :
    b4_01aaa_evBoxOk 4 ⟨485, 486, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_99 :
    b4_01aaa_evBoxOk 4 ⟨486, 487, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_100 :
    b4_01aaa_evBoxOk 4 ⟨487, 488, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_101 :
    b4_01aaa_evBoxOk 4 ⟨488, 489, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_102 :
    b4_01aaa_evBoxOk 4 ⟨489, 490, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_103 :
    b4_01aaa_evBoxOk 4 ⟨490, 491, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_104 :
    b4_01aaa_evBoxOk 4 ⟨491, 492, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_105 :
    b4_01aaa_evBoxOk 4 ⟨492, 493, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_106 :
    b4_01aaa_evBoxOk 4 ⟨493, 494, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_107 :
    b4_01aaa_evBoxOk 4 ⟨494, 495, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_108 :
    b4_01aaa_evBoxOk 4 ⟨495, 496, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_109 :
    b4_01aaa_evBoxOk 4 ⟨496, 497, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_110 :
    b4_01aaa_evBoxOk 4 ⟨497, 498, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_111 :
    b4_01aaa_evBoxOk 4 ⟨498, 499, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_112 :
    b4_01aaa_evBoxOk 4 ⟨499, 500, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_113 :
    b4_01aaa_evBoxOk 4 ⟨500, 501, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_114 :
    b4_01aaa_evBoxOk 4 ⟨501, 502, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_115 :
    b4_01aaa_evBoxOk 4 ⟨502, 503, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_116 :
    b4_01aaa_evBoxOk 4 ⟨503, 504, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_117 :
    b4_01aaa_evBoxOk 4 ⟨504, 505, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_118 :
    b4_01aaa_evBoxOk 4 ⟨505, 506, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_119 :
    b4_01aaa_evBoxOk 4 ⟨506, 507, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_120 :
    b4_01aaa_evBoxOk 4 ⟨507, 508, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_121 :
    b4_01aaa_evBoxOk 4 ⟨508, 509, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_122 :
    b4_01aaa_evBoxOk 4 ⟨509, 510, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_123 :
    b4_01aaa_evBoxOk 4 ⟨510, 511, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_124 :
    b4_01aaa_evBoxOk 4 ⟨511, 512, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_125 :
    b4_01aaa_evBoxOk 4 ⟨512, 513, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_126 :
    b4_01aaa_evBoxOk 4 ⟨513, 514, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_127 :
    b4_01aaa_evBoxOk 4 ⟨514, 515, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_128 :
    b4_01aaa_evBoxOk 4 ⟨515, 516, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_129 :
    b4_01aaa_evBoxOk 4 ⟨516, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_130 :
    b4_01aaa_evBoxOk 4 ⟨517, 518, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_131 :
    b4_01aaa_evBoxOk 4 ⟨518, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_132 :
    b4_01aaa_evBoxOk 4 ⟨519, 520, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_133 :
    b4_01aaa_evBoxOk 4 ⟨520, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_134 :
    b4_01aaa_evBoxOk 4 ⟨521, 522, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_135 :
    b4_01aaa_evBoxOk 4 ⟨522, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_136 :
    b4_01aaa_evBoxOk 4 ⟨523, 524, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_137 :
    b4_01aaa_evBoxOk 4 ⟨524, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_138 :
    b4_01aaa_evBoxOk 4 ⟨525, 526, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_139 :
    b4_01aaa_evBoxOk 4 ⟨526, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_140 :
    b4_01aaa_evBoxOk 4 ⟨527, 528, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_141 :
    b4_01aaa_evBoxOk 4 ⟨528, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_142 :
    b4_01aaa_evBoxOk 4 ⟨529, 530, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_143 :
    b4_01aaa_evBoxOk 4 ⟨530, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_144 :
    b4_01aaa_evBoxOk 4 ⟨531, 532, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_145 :
    b4_01aaa_evBoxOk 4 ⟨532, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_146 :
    b4_01aaa_evBoxOk 4 ⟨533, 534, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_147 :
    b4_01aaa_evBoxOk 4 ⟨534, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_148 :
    b4_01aaa_evBoxOk 4 ⟨535, 536, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_149 :
    b4_01aaa_evBoxOk 4 ⟨536, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_150 :
    b4_01aaa_evBoxOk 4 ⟨537, 538, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_151 :
    b4_01aaa_evBoxOk 4 ⟨538, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_152 :
    b4_01aaa_evBoxOk 4 ⟨539, 540, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_153 :
    b4_01aaa_evBoxOk 4 ⟨540, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_154 :
    b4_01aaa_evBoxOk 4 ⟨541, 542, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_155 :
    b4_01aaa_evBoxOk 4 ⟨542, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_156 :
    b4_01aaa_evBoxOk 4 ⟨543, 544, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_157 :
    b4_01aaa_evBoxOk 4 ⟨544, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_158 :
    b4_01aaa_evBoxOk 4 ⟨545, 546, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_159 :
    b4_01aaa_evBoxOk 4 ⟨273, 274, 32, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_160 :
    b4_01aaa_evBoxOk 4 ⟨274, 275, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_161 :
    b4_01aaa_evBoxOk 4 ⟨275, 276, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_162 :
    b4_01aaa_evBoxOk 4 ⟨276, 277, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_163 :
    b4_01aaa_evBoxOk 4 ⟨277, 278, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_164 :
    b4_01aaa_evBoxOk 4 ⟨278, 279, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_165 :
    b4_01aaa_evBoxOk 4 ⟨279, 280, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_166 :
    b4_01aaa_evBoxOk 4 ⟨280, 281, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_167 :
    b4_01aaa_evBoxOk 4 ⟨281, 282, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_168 :
    b4_01aaa_evBoxOk 4 ⟨282, 283, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_169 :
    b4_01aaa_evBoxOk 4 ⟨283, 284, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_170 :
    b4_01aaa_evBoxOk 4 ⟨284, 285, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_171 :
    b4_01aaa_evBoxOk 4 ⟨285, 286, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_172 :
    b4_01aaa_evBoxOk 4 ⟨286, 287, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_173 :
    b4_01aaa_evBoxOk 4 ⟨287, 288, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_174 :
    b4_01aaa_evBoxOk 4 ⟨288, 289, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_175 :
    b4_01aaa_evBoxOk 4 ⟨289, 290, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_176 :
    b4_01aaa_evBoxOk 4 ⟨290, 291, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_177 :
    b4_01aaa_evBoxOk 4 ⟨291, 292, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_178 :
    b4_01aaa_evBoxOk 4 ⟨292, 293, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_179 :
    b4_01aaa_evBoxOk 4 ⟨293, 294, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_180 :
    b4_01aaa_evBoxOk 4 ⟨294, 295, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_181 :
    b4_01aaa_evBoxOk 4 ⟨295, 296, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_182 :
    b4_01aaa_evBoxOk 4 ⟨296, 297, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_183 :
    b4_01aaa_evBoxOk 4 ⟨297, 298, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_184 :
    b4_01aaa_evBoxOk 4 ⟨298, 299, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_185 :
    b4_01aaa_evBoxOk 4 ⟨299, 300, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_186 :
    b4_01aaa_evBoxOk 4 ⟨300, 301, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_187 :
    b4_01aaa_evBoxOk 4 ⟨301, 302, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_188 :
    b4_01aaa_evBoxOk 4 ⟨302, 303, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_189 :
    b4_01aaa_evBoxOk 4 ⟨303, 304, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_190 :
    b4_01aaa_evBoxOk 4 ⟨304, 305, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_191 :
    b4_01aaa_evBoxOk 4 ⟨305, 306, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_192 :
    b4_01aaa_evBoxOk 4 ⟨306, 307, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_193 :
    b4_01aaa_evBoxOk 4 ⟨307, 308, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_194 :
    b4_01aaa_evBoxOk 4 ⟨308, 309, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_195 :
    b4_01aaa_evBoxOk 4 ⟨309, 310, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_196 :
    b4_01aaa_evBoxOk 4 ⟨310, 311, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_197 :
    b4_01aaa_evBoxOk 4 ⟨311, 312, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_198 :
    b4_01aaa_evBoxOk 4 ⟨312, 313, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_199 :
    b4_01aaa_evBoxOk 4 ⟨313, 314, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_200 :
    b4_01aaa_evBoxOk 4 ⟨314, 315, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_201 :
    b4_01aaa_evBoxOk 4 ⟨315, 316, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_202 :
    b4_01aaa_evBoxOk 4 ⟨316, 317, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_203 :
    b4_01aaa_evBoxOk 4 ⟨317, 318, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_204 :
    b4_01aaa_evBoxOk 4 ⟨318, 319, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_205 :
    b4_01aaa_evBoxOk 4 ⟨319, 320, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_206 :
    b4_01aaa_evBoxOk 4 ⟨320, 321, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_207 :
    b4_01aaa_evBoxOk 4 ⟨321, 322, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_208 :
    b4_01aaa_evBoxOk 4 ⟨322, 323, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_209 :
    b4_01aaa_evBoxOk 4 ⟨323, 324, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_210 :
    b4_01aaa_evBoxOk 4 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_211 :
    b4_01aaa_evBoxOk 4 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_212 :
    b4_01aaa_evBoxOk 4 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_213 :
    b4_01aaa_evBoxOk 4 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_214 :
    b4_01aaa_evBoxOk 4 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_215 :
    b4_01aaa_evBoxOk 4 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_216 :
    b4_01aaa_evBoxOk 4 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_217 :
    b4_01aaa_evBoxOk 4 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_218 :
    b4_01aaa_evBoxOk 4 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_219 :
    b4_01aaa_evBoxOk 4 ⟨333, 334, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_220 :
    b4_01aaa_evBoxOk 4 ⟨167, 168, 16, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_221 :
    b4_01aaa_evBoxOk 4 ⟨168, 169, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_222 :
    b4_01aaa_evBoxOk 4 ⟨169, 170, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_223 :
    b4_01aaa_evBoxOk 4 ⟨170, 171, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_224 :
    b4_01aaa_evBoxOk 4 ⟨171, 172, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_225 :
    b4_01aaa_evBoxOk 4 ⟨172, 173, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_226 :
    b4_01aaa_evBoxOk 4 ⟨173, 174, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_227 :
    b4_01aaa_evBoxOk 4 ⟨174, 175, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_228 :
    b4_01aaa_evBoxOk 4 ⟨175, 176, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_229 :
    b4_01aaa_evBoxOk 4 ⟨176, 177, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_230 :
    b4_01aaa_evBoxOk 4 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_231 :
    b4_01aaa_evBoxOk 4 ⟨178, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_232 :
    b4_01aaa_evBoxOk 4 ⟨179, 180, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_233 :
    b4_01aaa_evBoxOk 4 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_234 :
    b4_01aaa_evBoxOk 4 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_235 :
    b4_01aaa_evBoxOk 4 ⟨182, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_236 :
    b4_01aaa_evBoxOk 4 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_237 :
    b4_01aaa_evBoxOk 4 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_238 :
    b4_01aaa_evBoxOk 4 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_239 :
    b4_01aaa_evBoxOk 4 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_240 :
    b4_01aaa_evBoxOk 4 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_241 :
    b4_01aaa_evBoxOk 4 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_242 :
    b4_01aaa_evBoxOk 4 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_243 :
    b4_01aaa_evBoxOk 4 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_244 :
    b4_01aaa_evBoxOk 4 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_245 :
    b4_01aaa_evBoxOk 4 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_246 :
    b4_01aaa_evBoxOk 4 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_247 :
    b4_01aaa_evBoxOk 4 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_248 :
    b4_01aaa_evBoxOk 4 ⟨195, 197, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_249 :
    b4_01aaa_evBoxOk 4 ⟨197, 199, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_250 :
    b4_01aaa_evBoxOk 4 ⟨199, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_251 :
    b4_01aaa_evBoxOk 4 ⟨201, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_252 :
    b4_01aaa_evBoxOk 4 ⟨203, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_253 :
    b4_01aaa_evBoxOk 4 ⟨205, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_254 :
    b4_01aaa_evBoxOk 4 ⟨207, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_255 :
    b4_01aaa_evBoxOk 4 ⟨209, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_256 :
    b4_01aaa_evBoxOk 4 ⟨211, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_257 :
    b4_01aaa_evBoxOk 4 ⟨213, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_258 :
    b4_01aaa_evBoxOk 4 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_259 :
    b4_01aaa_evBoxOk 4 ⟨217, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_260 :
    b4_01aaa_evBoxOk 4 ⟨219, 221, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_261 :
    b4_01aaa_evBoxOk 4 ⟨221, 223, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_262 :
    b4_01aaa_evBoxOk 4 ⟨223, 225, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_263 :
    b4_01aaa_evBoxOk 4 ⟨225, 227, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_264 :
    b4_01aaa_evBoxOk 4 ⟨227, 229, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_265 :
    b4_01aaa_evBoxOk 4 ⟨229, 231, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_266 :
    b4_01aaa_evBoxOk 4 ⟨231, 233, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_267 :
    b4_01aaa_evBoxOk 4 ⟨233, 235, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_268 :
    b4_01aaa_evBoxOk 4 ⟨235, 237, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_269 :
    b4_01aaa_evBoxOk 4 ⟨237, 239, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_270 :
    b4_01aaa_evBoxOk 4 ⟨239, 241, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_271 :
    b4_01aaa_evBoxOk 4 ⟨241, 245, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_272 :
    b4_01aaa_evBoxOk 4 ⟨245, 249, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_273 :
    b4_01aaa_evBoxOk 4 ⟨249, 253, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_274 :
    b4_01aaa_evBoxOk 4 ⟨253, 257, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_275 :
    b4_01aaa_evBoxOk 4 ⟨257, 261, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_276 :
    b4_01aaa_evBoxOk 4 ⟨261, 265, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_277 :
    b4_01aaa_evBoxOk 4 ⟨265, 269, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_278 :
    b4_01aaa_evBoxOk 4 ⟨269, 273, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_279 :
    b4_01aaa_evBoxOk 4 ⟨273, 277, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_280 :
    b4_01aaa_evBoxOk 4 ⟨277, 281, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_281 :
    b4_01aaa_evBoxOk 4 ⟨281, 285, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_282 :
    b4_01aaa_evBoxOk 4 ⟨285, 289, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_283 :
    b4_01aaa_evBoxOk 4 ⟨289, 293, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_284 :
    b4_01aaa_evBoxOk 4 ⟨293, 297, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_285 :
    b4_01aaa_evBoxOk 4 ⟨297, 301, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_286 :
    b4_01aaa_evBoxOk 4 ⟨301, 305, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_287 :
    b4_01aaa_evBoxOk 4 ⟨305, 309, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_288 :
    b4_01aaa_evBoxOk 4 ⟨309, 313, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_289 :
    b4_01aaa_evBoxOk 4 ⟨313, 317, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_290 :
    b4_01aaa_evBoxOk 4 ⟨317, 321, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_291 :
    b4_01aaa_evBoxOk 4 ⟨321, 325, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_292 :
    b4_01aaa_evBoxOk 4 ⟨325, 333, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_293 :
    b4_01aaa_evBoxOk 4 ⟨333, 341, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_294 :
    b4_01aaa_evBoxOk 4 ⟨341, 349, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_295 :
    b4_01aaa_evBoxOk 4 ⟨349, 357, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_296 :
    b4_01aaa_evBoxOk 4 ⟨357, 365, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_297 :
    b4_01aaa_evBoxOk 4 ⟨365, 373, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_298 :
    b4_01aaa_evBoxOk 4 ⟨373, 381, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_299 :
    b4_01aaa_evBoxOk 4 ⟨381, 389, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_300 :
    b4_01aaa_evBoxOk 4 ⟨389, 397, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_301 :
    b4_01aaa_evBoxOk 4 ⟨397, 405, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_302 :
    b4_01aaa_evBoxOk 4 ⟨405, 413, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_303 :
    b4_01aaa_evBoxOk 4 ⟨413, 421, 16, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_304 :
    b4_01aaa_evBoxOk 4 ⟨421, 429, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_305 :
    b4_01aaa_evBoxOk 4 ⟨429, 437, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_306 :
    b4_01aaa_evBoxOk 4 ⟨437, 445, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_307 :
    b4_01aaa_evBoxOk 4 ⟨445, 453, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_308 :
    b4_01aaa_evBoxOk 4 ⟨453, 461, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_309 :
    b4_01aaa_evBoxOk 4 ⟨461, 469, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_310 :
    b4_01aaa_evBoxOk 4 ⟨469, 477, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_311 :
    b4_01aaa_evBoxOk 4 ⟨477, 485, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_312 :
    b4_01aaa_evBoxOk 4 ⟨485, 493, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_313 :
    b4_01aaa_evBoxOk 4 ⟨493, 509, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_314 :
    b4_01aaa_evBoxOk 4 ⟨509, 525, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_315 :
    b4_01aaa_evBoxOk 4 ⟨525, 541, 16, 8, 5, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_316 :
    b4_01aaa_evBoxOk 4 ⟨541, 557, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_317 :
    b4_01aaa_evBoxOk 4 ⟨557, 573, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_318 :
    b4_01aaa_evBoxOk 4 ⟨573, 589, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_319 :
    b4_01aaa_evBoxOk 4 ⟨589, 605, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_320 :
    b4_01aaa_evBoxOk 4 ⟨605, 621, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_321 :
    b4_01aaa_evBoxOk 4 ⟨621, 637, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_322 :
    b4_01aaa_evBoxOk 4 ⟨637, 653, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_323 :
    b4_01aaa_evBoxOk 4 ⟨653, 669, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_324 :
    b4_01aaa_evBoxOk 4 ⟨669, 685, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_325 :
    b4_01aaa_evBoxOk 4 ⟨685, 701, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_326 :
    b4_01aaa_evBoxOk 4 ⟨701, 717, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_327 :
    b4_01aaa_evBoxOk 4 ⟨717, 733, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_328 :
    b4_01aaa_evBoxOk 4 ⟨733, 749, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_329 :
    b4_01aaa_evBoxOk 4 ⟨749, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_01aaa_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01aaa_m11 b4_01aaa_m12 b4_01aaa_m22
      b4_01aaa_m11Col b4_01aaa_m12Col b4_01aaa_m22Col
      b4_01aaa_hsI b4_01aaa_hσI b4_01aaa_heI
      4 48 1
      415 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01aaa_m11 b4_01aaa_m12 b4_01aaa_m22
      b4_01aaa_m11Col b4_01aaa_m12Col b4_01aaa_m22Col
      b4_01aaa_hsI b4_01aaa_hσI b4_01aaa_heI
      4 48 1
      5 1 (b4_01aaa_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_59 <|
  hr
private theorem b4_01aaa_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01aaa_m11 b4_01aaa_m12 b4_01aaa_m22
      b4_01aaa_m11Col b4_01aaa_m12Col b4_01aaa_m22Col
      b4_01aaa_hsI b4_01aaa_hσI b4_01aaa_heI
      4 48 1
      507 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01aaa_m11 b4_01aaa_m12 b4_01aaa_m22
      b4_01aaa_m11Col b4_01aaa_m12Col b4_01aaa_m22Col
      b4_01aaa_hsI b4_01aaa_hσI b4_01aaa_heI
      4 48 1
      415 64 (b4_01aaa_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_119 <|
  hr
private theorem b4_01aaa_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01aaa_m11 b4_01aaa_m12 b4_01aaa_m22
      b4_01aaa_m11Col b4_01aaa_m12Col b4_01aaa_m22Col
      b4_01aaa_hsI b4_01aaa_hσI b4_01aaa_heI
      4 48 1
      294 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01aaa_m11 b4_01aaa_m12 b4_01aaa_m22
      b4_01aaa_m11Col b4_01aaa_m12Col b4_01aaa_m22Col
      b4_01aaa_hsI b4_01aaa_hσI b4_01aaa_heI
      4 48 1
      507 64 (b4_01aaa_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_179 <|
  hr
private theorem b4_01aaa_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01aaa_m11 b4_01aaa_m12 b4_01aaa_m22
      b4_01aaa_m11Col b4_01aaa_m12Col b4_01aaa_m22Col
      b4_01aaa_hsI b4_01aaa_hσI b4_01aaa_heI
      4 48 1
      187 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01aaa_m11 b4_01aaa_m12 b4_01aaa_m22
      b4_01aaa_m11Col b4_01aaa_m12Col b4_01aaa_m22Col
      b4_01aaa_hsI b4_01aaa_hσI b4_01aaa_heI
      4 48 1
      294 32 (b4_01aaa_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_239 <|
  hr
private theorem b4_01aaa_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01aaa_m11 b4_01aaa_m12 b4_01aaa_m22
      b4_01aaa_m11Col b4_01aaa_m12Col b4_01aaa_m22Col
      b4_01aaa_hsI b4_01aaa_hσI b4_01aaa_heI
      4 48 1
      389 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01aaa_m11 b4_01aaa_m12 b4_01aaa_m22
      b4_01aaa_m11Col b4_01aaa_m12Col b4_01aaa_m22Col
      b4_01aaa_hsI b4_01aaa_hσI b4_01aaa_heI
      4 48 1
      187 16 (b4_01aaa_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_299 <|
  hr
private theorem b4_01aaa_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01aaa_m11 b4_01aaa_m12 b4_01aaa_m22
      b4_01aaa_m11Col b4_01aaa_m12Col b4_01aaa_m22Col
      b4_01aaa_hsI b4_01aaa_hσI b4_01aaa_heI
      4 48 1
      389 16 b4_01aaa_ev4_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_01aaa_ev4_329 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b4_01aaa_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_01aaa_m11 b4_01aaa_m12 b4_01aaa_m22
      b4_01aaa_m11Col b4_01aaa_m12Col b4_01aaa_m22Col
      b4_01aaa_hsI b4_01aaa_hσI b4_01aaa_heI
      4 48 1
      5 1 b4_01aaa_ev4_boxes = true :=
  b4_01aaa_ev4_ok_s0 <|
  b4_01aaa_ev4_ok_s1 <|
  b4_01aaa_ev4_ok_s2 <|
  b4_01aaa_ev4_ok_s3 <|
  b4_01aaa_ev4_ok_s4 <|
  b4_01aaa_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
