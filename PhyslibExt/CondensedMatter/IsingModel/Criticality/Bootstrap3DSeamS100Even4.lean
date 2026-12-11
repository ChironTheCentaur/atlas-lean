/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Core

/-!
# Mixed Even Chunk 4 for `[0.5145,0.515]x[1.368,1.3695]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `sms1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms1_00_ev8_0 :
    sms1_00_evBoxOk 8 ⟨576, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_1 :
    sms1_00_evBoxOk 8 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_2 :
    sms1_00_evBoxOk 8 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_3 :
    sms1_00_evBoxOk 8 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_4 :
    sms1_00_evBoxOk 8 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_5 :
    sms1_00_evBoxOk 8 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_6 :
    sms1_00_evBoxOk 8 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_7 :
    sms1_00_evBoxOk 8 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_8 :
    sms1_00_evBoxOk 8 ⟨591, 593, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_9 :
    sms1_00_evBoxOk 8 ⟨593, 594, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_10 :
    sms1_00_evBoxOk 8 ⟨594, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_11 :
    sms1_00_evBoxOk 8 ⟨595, 596, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_12 :
    sms1_00_evBoxOk 8 ⟨596, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_13 :
    sms1_00_evBoxOk 8 ⟨597, 598, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_14 :
    sms1_00_evBoxOk 8 ⟨598, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_15 :
    sms1_00_evBoxOk 8 ⟨599, 600, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_16 :
    sms1_00_evBoxOk 8 ⟨600, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_17 :
    sms1_00_evBoxOk 8 ⟨601, 602, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_18 :
    sms1_00_evBoxOk 8 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_19 :
    sms1_00_evBoxOk 8 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_20 :
    sms1_00_evBoxOk 8 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_21 :
    sms1_00_evBoxOk 8 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_22 :
    sms1_00_evBoxOk 8 ⟨606, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_23 :
    sms1_00_evBoxOk 8 ⟨607, 608, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_24 :
    sms1_00_evBoxOk 8 ⟨304, 305, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_25 :
    sms1_00_evBoxOk 8 ⟨305, 306, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_26 :
    sms1_00_evBoxOk 8 ⟨306, 307, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_27 :
    sms1_00_evBoxOk 8 ⟨307, 308, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_28 :
    sms1_00_evBoxOk 8 ⟨308, 309, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_29 :
    sms1_00_evBoxOk 8 ⟨309, 310, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_30 :
    sms1_00_evBoxOk 8 ⟨310, 311, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_31 :
    sms1_00_evBoxOk 8 ⟨311, 312, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_32 :
    sms1_00_evBoxOk 8 ⟨312, 313, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_33 :
    sms1_00_evBoxOk 8 ⟨313, 314, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_34 :
    sms1_00_evBoxOk 8 ⟨314, 315, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_35 :
    sms1_00_evBoxOk 8 ⟨315, 316, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_36 :
    sms1_00_evBoxOk 8 ⟨316, 317, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_37 :
    sms1_00_evBoxOk 8 ⟨317, 318, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_38 :
    sms1_00_evBoxOk 8 ⟨318, 319, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_39 :
    sms1_00_evBoxOk 8 ⟨319, 320, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_40 :
    sms1_00_evBoxOk 8 ⟨320, 321, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_41 :
    sms1_00_evBoxOk 8 ⟨321, 322, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_42 :
    sms1_00_evBoxOk 8 ⟨322, 323, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_43 :
    sms1_00_evBoxOk 8 ⟨323, 324, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_44 :
    sms1_00_evBoxOk 8 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_45 :
    sms1_00_evBoxOk 8 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_46 :
    sms1_00_evBoxOk 8 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_47 :
    sms1_00_evBoxOk 8 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_48 :
    sms1_00_evBoxOk 8 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_49 :
    sms1_00_evBoxOk 8 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_50 :
    sms1_00_evBoxOk 8 ⟨330, 331, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_51 :
    sms1_00_evBoxOk 8 ⟨331, 332, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_52 :
    sms1_00_evBoxOk 8 ⟨664, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_53 :
    sms1_00_evBoxOk 8 ⟨665, 666, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_54 :
    sms1_00_evBoxOk 8 ⟨666, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_55 :
    sms1_00_evBoxOk 8 ⟨667, 668, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_56 :
    sms1_00_evBoxOk 8 ⟨668, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_57 :
    sms1_00_evBoxOk 8 ⟨669, 670, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_58 :
    sms1_00_evBoxOk 8 ⟨670, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_59 :
    sms1_00_evBoxOk 8 ⟨671, 672, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_60 :
    sms1_00_evBoxOk 8 ⟨672, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_61 :
    sms1_00_evBoxOk 8 ⟨673, 674, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_62 :
    sms1_00_evBoxOk 8 ⟨674, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_63 :
    sms1_00_evBoxOk 8 ⟨675, 676, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_64 :
    sms1_00_evBoxOk 8 ⟨676, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_65 :
    sms1_00_evBoxOk 8 ⟨677, 678, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_66 :
    sms1_00_evBoxOk 8 ⟨678, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_67 :
    sms1_00_evBoxOk 8 ⟨679, 680, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_68 :
    sms1_00_evBoxOk 8 ⟨680, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_69 :
    sms1_00_evBoxOk 8 ⟨681, 682, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_70 :
    sms1_00_evBoxOk 8 ⟨682, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_71 :
    sms1_00_evBoxOk 8 ⟨683, 684, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_72 :
    sms1_00_evBoxOk 8 ⟨684, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_73 :
    sms1_00_evBoxOk 8 ⟨685, 686, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_74 :
    sms1_00_evBoxOk 8 ⟨343, 344, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_75 :
    sms1_00_evBoxOk 8 ⟨344, 345, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_76 :
    sms1_00_evBoxOk 8 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_77 :
    sms1_00_evBoxOk 8 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_78 :
    sms1_00_evBoxOk 8 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_79 :
    sms1_00_evBoxOk 8 ⟨348, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_80 :
    sms1_00_evBoxOk 8 ⟨349, 350, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_81 :
    sms1_00_evBoxOk 8 ⟨350, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_82 :
    sms1_00_evBoxOk 8 ⟨351, 352, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_83 :
    sms1_00_evBoxOk 8 ⟨352, 353, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_84 :
    sms1_00_evBoxOk 8 ⟨353, 354, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_85 :
    sms1_00_evBoxOk 8 ⟨354, 355, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_86 :
    sms1_00_evBoxOk 8 ⟨355, 356, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_87 :
    sms1_00_evBoxOk 8 ⟨356, 357, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_88 :
    sms1_00_evBoxOk 8 ⟨357, 359, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_89 :
    sms1_00_evBoxOk 8 ⟨359, 361, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_90 :
    sms1_00_evBoxOk 8 ⟨361, 363, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_91 :
    sms1_00_evBoxOk 8 ⟨363, 365, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_92 :
    sms1_00_evBoxOk 8 ⟨365, 367, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_93 :
    sms1_00_evBoxOk 8 ⟨367, 369, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_94 :
    sms1_00_evBoxOk 8 ⟨369, 371, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_95 :
    sms1_00_evBoxOk 8 ⟨371, 373, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_96 :
    sms1_00_evBoxOk 8 ⟨373, 375, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_97 :
    sms1_00_evBoxOk 8 ⟨375, 377, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_98 :
    sms1_00_evBoxOk 8 ⟨377, 379, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_99 :
    sms1_00_evBoxOk 8 ⟨379, 381, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_100 :
    sms1_00_evBoxOk 8 ⟨381, 383, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_101 :
    sms1_00_evBoxOk 8 ⟨383, 385, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_102 :
    sms1_00_evBoxOk 8 ⟨385, 387, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_103 :
    sms1_00_evBoxOk 8 ⟨387, 389, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_104 :
    sms1_00_evBoxOk 8 ⟨389, 391, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_105 :
    sms1_00_evBoxOk 8 ⟨391, 393, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_106 :
    sms1_00_evBoxOk 8 ⟨393, 395, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_107 :
    sms1_00_evBoxOk 8 ⟨395, 397, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_108 :
    sms1_00_evBoxOk 8 ⟨397, 401, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_109 :
    sms1_00_evBoxOk 8 ⟨401, 405, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_110 :
    sms1_00_evBoxOk 8 ⟨405, 409, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_111 :
    sms1_00_evBoxOk 8 ⟨409, 413, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_112 :
    sms1_00_evBoxOk 8 ⟨413, 417, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_113 :
    sms1_00_evBoxOk 8 ⟨417, 421, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_114 :
    sms1_00_evBoxOk 8 ⟨421, 425, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_115 :
    sms1_00_evBoxOk 8 ⟨425, 429, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_116 :
    sms1_00_evBoxOk 8 ⟨429, 433, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_117 :
    sms1_00_evBoxOk 8 ⟨433, 437, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_118 :
    sms1_00_evBoxOk 8 ⟨437, 441, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_119 :
    sms1_00_evBoxOk 8 ⟨441, 445, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_120 :
    sms1_00_evBoxOk 8 ⟨445, 449, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_121 :
    sms1_00_evBoxOk 8 ⟨449, 453, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_122 :
    sms1_00_evBoxOk 8 ⟨453, 457, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_123 :
    sms1_00_evBoxOk 8 ⟨457, 461, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_124 :
    sms1_00_evBoxOk 8 ⟨461, 465, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_125 :
    sms1_00_evBoxOk 8 ⟨465, 469, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_126 :
    sms1_00_evBoxOk 8 ⟨469, 473, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_127 :
    sms1_00_evBoxOk 8 ⟨473, 477, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_128 :
    sms1_00_evBoxOk 8 ⟨477, 481, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_129 :
    sms1_00_evBoxOk 8 ⟨481, 485, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_130 :
    sms1_00_evBoxOk 8 ⟨485, 489, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_131 :
    sms1_00_evBoxOk 8 ⟨489, 493, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_132 :
    sms1_00_evBoxOk 8 ⟨493, 497, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_133 :
    sms1_00_evBoxOk 8 ⟨497, 501, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_134 :
    sms1_00_evBoxOk 8 ⟨501, 505, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_135 :
    sms1_00_evBoxOk 8 ⟨505, 509, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_136 :
    sms1_00_evBoxOk 8 ⟨509, 513, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_137 :
    sms1_00_evBoxOk 8 ⟨513, 517, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_138 :
    sms1_00_evBoxOk 8 ⟨517, 521, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_139 :
    sms1_00_evBoxOk 8 ⟨521, 525, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_140 :
    sms1_00_evBoxOk 8 ⟨525, 529, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_141 :
    sms1_00_evBoxOk 8 ⟨529, 533, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_142 :
    sms1_00_evBoxOk 8 ⟨533, 537, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_143 :
    sms1_00_evBoxOk 8 ⟨537, 541, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_144 :
    sms1_00_evBoxOk 8 ⟨541, 545, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_145 :
    sms1_00_evBoxOk 8 ⟨545, 549, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_146 :
    sms1_00_evBoxOk 8 ⟨549, 553, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_147 :
    sms1_00_evBoxOk 8 ⟨553, 557, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_148 :
    sms1_00_evBoxOk 8 ⟨557, 561, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_149 :
    sms1_00_evBoxOk 8 ⟨561, 565, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_150 :
    sms1_00_evBoxOk 8 ⟨565, 569, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_151 :
    sms1_00_evBoxOk 8 ⟨569, 577, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_152 :
    sms1_00_evBoxOk 8 ⟨577, 585, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_153 :
    sms1_00_evBoxOk 8 ⟨585, 593, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_154 :
    sms1_00_evBoxOk 8 ⟨593, 601, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_155 :
    sms1_00_evBoxOk 8 ⟨601, 609, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_156 :
    sms1_00_evBoxOk 8 ⟨609, 617, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_157 :
    sms1_00_evBoxOk 8 ⟨617, 625, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_158 :
    sms1_00_evBoxOk 8 ⟨625, 633, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_159 :
    sms1_00_evBoxOk 8 ⟨633, 641, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_160 :
    sms1_00_evBoxOk 8 ⟨641, 649, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_161 :
    sms1_00_evBoxOk 8 ⟨649, 657, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_162 :
    sms1_00_evBoxOk 8 ⟨657, 665, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_163 :
    sms1_00_evBoxOk 8 ⟨665, 673, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_164 :
    sms1_00_evBoxOk 8 ⟨673, 681, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_165 :
    sms1_00_evBoxOk 8 ⟨681, 689, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_166 :
    sms1_00_evBoxOk 8 ⟨689, 697, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_167 :
    sms1_00_evBoxOk 8 ⟨697, 705, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_168 :
    sms1_00_evBoxOk 8 ⟨705, 713, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_169 :
    sms1_00_evBoxOk 8 ⟨713, 721, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_170 :
    sms1_00_evBoxOk 8 ⟨721, 729, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_171 :
    sms1_00_evBoxOk 8 ⟨729, 737, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_172 :
    sms1_00_evBoxOk 8 ⟨737, 753, 32, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_173 :
    sms1_00_evBoxOk 8 ⟨753, 769, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_174 :
    sms1_00_evBoxOk 8 ⟨769, 785, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_175 :
    sms1_00_evBoxOk 8 ⟨785, 801, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_176 :
    sms1_00_evBoxOk 8 ⟨801, 817, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_177 :
    sms1_00_evBoxOk 8 ⟨817, 833, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_178 :
    sms1_00_evBoxOk 8 ⟨833, 849, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_179 :
    sms1_00_evBoxOk 8 ⟨849, 865, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_180 :
    sms1_00_evBoxOk 8 ⟨865, 881, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_181 :
    sms1_00_evBoxOk 8 ⟨881, 897, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_182 :
    sms1_00_evBoxOk 8 ⟨897, 913, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_183 :
    sms1_00_evBoxOk 8 ⟨913, 929, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_184 :
    sms1_00_evBoxOk 8 ⟨929, 945, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_185 :
    sms1_00_evBoxOk 8 ⟨945, 961, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_186 :
    sms1_00_evBoxOk 8 ⟨961, 977, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_187 :
    sms1_00_evBoxOk 8 ⟨977, 993, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_188 :
    sms1_00_evBoxOk 8 ⟨993, 1009, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_189 :
    sms1_00_evBoxOk 8 ⟨1009, 1025, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_190 :
    sms1_00_evBoxOk 8 ⟨1025, 1041, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_191 :
    sms1_00_evBoxOk 8 ⟨1041, 1073, 32, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_192 :
    sms1_00_evBoxOk 8 ⟨1073, 1105, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_193 :
    sms1_00_evBoxOk 8 ⟨1105, 1137, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_194 :
    sms1_00_evBoxOk 8 ⟨1137, 1169, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_195 :
    sms1_00_evBoxOk 8 ⟨1169, 1201, 32, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_196 :
    sms1_00_evBoxOk 8 ⟨1201, 1233, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_197 :
    sms1_00_evBoxOk 8 ⟨1233, 1265, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_198 :
    sms1_00_evBoxOk 8 ⟨1265, 1297, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_199 :
    sms1_00_evBoxOk 8 ⟨1297, 1329, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_200 :
    sms1_00_evBoxOk 8 ⟨1329, 1361, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_201 :
    sms1_00_evBoxOk 8 ⟨1361, 1393, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_202 :
    sms1_00_evBoxOk 8 ⟨1393, 1425, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_203 :
    sms1_00_evBoxOk 8 ⟨1425, 1457, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_204 :
    sms1_00_evBoxOk 8 ⟨1457, 1489, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_205 :
    sms1_00_evBoxOk 8 ⟨1489, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      8 48 1
      672 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      8 48 1
      9 1 (sms1_00_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_59 <|
  hr
private theorem sms1_00_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      8 48 1
      445 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      8 48 1
      672 64 (sms1_00_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_119 <|
  hr
private theorem sms1_00_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      8 48 1
      865 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      8 48 1
      445 32 (sms1_00_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_179 <|
  hr
private theorem sms1_00_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      8 48 1
      865 32 sms1_00_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev8_205 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem sms1_00_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      8 48 1
      9 1 sms1_00_ev8_boxes = true :=
  sms1_00_ev8_ok_s0 <|
  sms1_00_ev8_ok_s1 <|
  sms1_00_ev8_ok_s2 <|
  sms1_00_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
