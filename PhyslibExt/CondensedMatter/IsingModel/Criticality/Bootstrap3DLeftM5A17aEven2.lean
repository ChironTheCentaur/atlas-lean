/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A17aCore

/-!
# Mixed Even Chunk 2 for `[0.5105,0.512]x[1.23,1.235]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m5a_17a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_17a_ev4_0 :
    m5a_17a_evBoxOk 4 ⟨320, 321, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_1 :
    m5a_17a_evBoxOk 4 ⟨321, 323, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_2 :
    m5a_17a_evBoxOk 4 ⟨323, 327, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_3 :
    m5a_17a_evBoxOk 4 ⟨327, 331, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_4 :
    m5a_17a_evBoxOk 4 ⟨331, 335, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_5 :
    m5a_17a_evBoxOk 4 ⟨335, 339, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_6 :
    m5a_17a_evBoxOk 4 ⟨339, 343, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_7 :
    m5a_17a_evBoxOk 4 ⟨343, 347, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_8 :
    m5a_17a_evBoxOk 4 ⟨347, 351, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_9 :
    m5a_17a_evBoxOk 4 ⟨351, 355, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_10 :
    m5a_17a_evBoxOk 4 ⟨355, 359, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_11 :
    m5a_17a_evBoxOk 4 ⟨359, 363, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_12 :
    m5a_17a_evBoxOk 4 ⟨363, 367, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_13 :
    m5a_17a_evBoxOk 4 ⟨367, 371, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_14 :
    m5a_17a_evBoxOk 4 ⟨371, 375, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_15 :
    m5a_17a_evBoxOk 4 ⟨375, 379, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_16 :
    m5a_17a_evBoxOk 4 ⟨379, 383, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_17 :
    m5a_17a_evBoxOk 4 ⟨383, 387, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_18 :
    m5a_17a_evBoxOk 4 ⟨387, 391, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_19 :
    m5a_17a_evBoxOk 4 ⟨391, 395, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_20 :
    m5a_17a_evBoxOk 4 ⟨395, 399, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_21 :
    m5a_17a_evBoxOk 4 ⟨399, 403, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_22 :
    m5a_17a_evBoxOk 4 ⟨403, 407, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_23 :
    m5a_17a_evBoxOk 4 ⟨407, 411, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_24 :
    m5a_17a_evBoxOk 4 ⟨411, 415, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_25 :
    m5a_17a_evBoxOk 4 ⟨415, 419, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_26 :
    m5a_17a_evBoxOk 4 ⟨419, 423, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_27 :
    m5a_17a_evBoxOk 4 ⟨423, 427, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_28 :
    m5a_17a_evBoxOk 4 ⟨427, 431, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_29 :
    m5a_17a_evBoxOk 4 ⟨431, 435, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_30 :
    m5a_17a_evBoxOk 4 ⟨435, 439, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_31 :
    m5a_17a_evBoxOk 4 ⟨439, 441, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_32 :
    m5a_17a_evBoxOk 4 ⟨441, 443, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_33 :
    m5a_17a_evBoxOk 4 ⟨443, 445, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_34 :
    m5a_17a_evBoxOk 4 ⟨445, 447, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_35 :
    m5a_17a_evBoxOk 4 ⟨447, 449, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_36 :
    m5a_17a_evBoxOk 4 ⟨449, 451, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_37 :
    m5a_17a_evBoxOk 4 ⟨451, 453, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_38 :
    m5a_17a_evBoxOk 4 ⟨453, 455, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_39 :
    m5a_17a_evBoxOk 4 ⟨455, 457, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_40 :
    m5a_17a_evBoxOk 4 ⟨457, 459, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_41 :
    m5a_17a_evBoxOk 4 ⟨459, 461, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_42 :
    m5a_17a_evBoxOk 4 ⟨461, 463, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_43 :
    m5a_17a_evBoxOk 4 ⟨463, 465, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_44 :
    m5a_17a_evBoxOk 4 ⟨465, 467, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_45 :
    m5a_17a_evBoxOk 4 ⟨467, 469, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_46 :
    m5a_17a_evBoxOk 4 ⟨469, 471, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_47 :
    m5a_17a_evBoxOk 4 ⟨471, 473, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_48 :
    m5a_17a_evBoxOk 4 ⟨473, 475, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_49 :
    m5a_17a_evBoxOk 4 ⟨475, 477, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_50 :
    m5a_17a_evBoxOk 4 ⟨477, 479, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_51 :
    m5a_17a_evBoxOk 4 ⟨479, 481, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_52 :
    m5a_17a_evBoxOk 4 ⟨481, 483, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_53 :
    m5a_17a_evBoxOk 4 ⟨483, 485, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_54 :
    m5a_17a_evBoxOk 4 ⟨485, 487, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_55 :
    m5a_17a_evBoxOk 4 ⟨487, 489, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_56 :
    m5a_17a_evBoxOk 4 ⟨489, 491, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_57 :
    m5a_17a_evBoxOk 4 ⟨491, 493, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_58 :
    m5a_17a_evBoxOk 4 ⟨493, 495, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_59 :
    m5a_17a_evBoxOk 4 ⟨495, 497, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_60 :
    m5a_17a_evBoxOk 4 ⟨497, 499, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_61 :
    m5a_17a_evBoxOk 4 ⟨499, 501, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_62 :
    m5a_17a_evBoxOk 4 ⟨501, 503, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_63 :
    m5a_17a_evBoxOk 4 ⟨503, 505, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_64 :
    m5a_17a_evBoxOk 4 ⟨505, 507, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_65 :
    m5a_17a_evBoxOk 4 ⟨507, 509, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_66 :
    m5a_17a_evBoxOk 4 ⟨509, 511, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_67 :
    m5a_17a_evBoxOk 4 ⟨511, 515, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_68 :
    m5a_17a_evBoxOk 4 ⟨515, 519, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_69 :
    m5a_17a_evBoxOk 4 ⟨519, 523, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_70 :
    m5a_17a_evBoxOk 4 ⟨523, 527, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_71 :
    m5a_17a_evBoxOk 4 ⟨527, 531, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_72 :
    m5a_17a_evBoxOk 4 ⟨531, 535, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_73 :
    m5a_17a_evBoxOk 4 ⟨535, 539, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_74 :
    m5a_17a_evBoxOk 4 ⟨539, 543, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_75 :
    m5a_17a_evBoxOk 4 ⟨543, 547, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_76 :
    m5a_17a_evBoxOk 4 ⟨547, 551, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_77 :
    m5a_17a_evBoxOk 4 ⟨551, 555, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_78 :
    m5a_17a_evBoxOk 4 ⟨555, 559, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_79 :
    m5a_17a_evBoxOk 4 ⟨559, 567, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_80 :
    m5a_17a_evBoxOk 4 ⟨567, 575, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_81 :
    m5a_17a_evBoxOk 4 ⟨575, 583, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_82 :
    m5a_17a_evBoxOk 4 ⟨583, 591, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_83 :
    m5a_17a_evBoxOk 4 ⟨591, 599, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_84 :
    m5a_17a_evBoxOk 4 ⟨599, 607, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_85 :
    m5a_17a_evBoxOk 4 ⟨607, 615, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_86 :
    m5a_17a_evBoxOk 4 ⟨615, 623, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_87 :
    m5a_17a_evBoxOk 4 ⟨623, 631, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_88 :
    m5a_17a_evBoxOk 4 ⟨631, 639, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_89 :
    m5a_17a_evBoxOk 4 ⟨639, 647, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_90 :
    m5a_17a_evBoxOk 4 ⟨647, 655, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_91 :
    m5a_17a_evBoxOk 4 ⟨655, 663, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_92 :
    m5a_17a_evBoxOk 4 ⟨663, 679, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_93 :
    m5a_17a_evBoxOk 4 ⟨679, 695, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_94 :
    m5a_17a_evBoxOk 4 ⟨695, 711, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_95 :
    m5a_17a_evBoxOk 4 ⟨711, 727, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_96 :
    m5a_17a_evBoxOk 4 ⟨727, 743, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_97 :
    m5a_17a_evBoxOk 4 ⟨743, 759, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_98 :
    m5a_17a_evBoxOk 4 ⟨759, 775, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_99 :
    m5a_17a_evBoxOk 4 ⟨775, 791, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_100 :
    m5a_17a_evBoxOk 4 ⟨791, 807, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_101 :
    m5a_17a_evBoxOk 4 ⟨807, 823, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_102 :
    m5a_17a_evBoxOk 4 ⟨823, 839, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_103 :
    m5a_17a_evBoxOk 4 ⟨839, 855, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_104 :
    m5a_17a_evBoxOk 4 ⟨855, 871, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_105 :
    m5a_17a_evBoxOk 4 ⟨871, 903, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_106 :
    m5a_17a_evBoxOk 4 ⟨903, 935, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_107 :
    m5a_17a_evBoxOk 4 ⟨935, 967, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_108 :
    m5a_17a_evBoxOk 4 ⟨967, 999, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_109 :
    m5a_17a_evBoxOk 4 ⟨999, 1031, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_110 :
    m5a_17a_evBoxOk 4 ⟨1031, 1063, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_111 :
    m5a_17a_evBoxOk 4 ⟨1063, 1095, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_112 :
    m5a_17a_evBoxOk 4 ⟨1095, 1127, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_113 :
    m5a_17a_evBoxOk 4 ⟨1127, 1159, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_114 :
    m5a_17a_evBoxOk 4 ⟨1159, 1191, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_115 :
    m5a_17a_evBoxOk 4 ⟨1191, 1223, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_116 :
    m5a_17a_evBoxOk 4 ⟨1223, 1255, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_117 :
    m5a_17a_evBoxOk 4 ⟨1255, 1287, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_118 :
    m5a_17a_evBoxOk 4 ⟨1287, 1319, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_119 :
    m5a_17a_evBoxOk 4 ⟨1319, 1351, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_120 :
    m5a_17a_evBoxOk 4 ⟨1351, 1415, 64, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_121 :
    m5a_17a_evBoxOk 4 ⟨1415, 1479, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_122 :
    m5a_17a_evBoxOk 4 ⟨1479, 1543, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_123 :
    m5a_17a_evBoxOk 4 ⟨1543, 1607, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_124 :
    m5a_17a_evBoxOk 4 ⟨1607, 1671, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_125 :
    m5a_17a_evBoxOk 4 ⟨1671, 1735, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_126 :
    m5a_17a_evBoxOk 4 ⟨1735, 1799, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_127 :
    m5a_17a_evBoxOk 4 ⟨1799, 1863, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_128 :
    m5a_17a_evBoxOk 4 ⟨1863, 1927, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_129 :
    m5a_17a_evBoxOk 4 ⟨1927, 1991, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_130 :
    m5a_17a_evBoxOk 4 ⟨1991, 2055, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_131 :
    m5a_17a_evBoxOk 4 ⟨2055, 2119, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_132 :
    m5a_17a_evBoxOk 4 ⟨2119, 2183, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_133 :
    m5a_17a_evBoxOk 4 ⟨2183, 2247, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_134 :
    m5a_17a_evBoxOk 4 ⟨2247, 2311, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_135 :
    m5a_17a_evBoxOk 4 ⟨2311, 2375, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_136 :
    m5a_17a_evBoxOk 4 ⟨2375, 2439, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_137 :
    m5a_17a_evBoxOk 4 ⟨2439, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_17a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17a_m11 m5a_17a_m12 m5a_17a_m22
      m5a_17a_m11Col m5a_17a_m12Col m5a_17a_m22Col
      m5a_17a_hsI m5a_17a_hσI m5a_17a_heI
      4 40 1
      497 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17a_m11 m5a_17a_m12 m5a_17a_m22
      m5a_17a_m11Col m5a_17a_m12Col m5a_17a_m22Col
      m5a_17a_hsI m5a_17a_hσI m5a_17a_heI
      4 40 1
      5 1 (m5a_17a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_59 <|
  hr
private theorem m5a_17a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17a_m11 m5a_17a_m12 m5a_17a_m22
      m5a_17a_m11Col m5a_17a_m12Col m5a_17a_m22Col
      m5a_17a_hsI m5a_17a_hσI m5a_17a_heI
      4 40 1
      1351 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17a_m11 m5a_17a_m12 m5a_17a_m22
      m5a_17a_m11Col m5a_17a_m12Col m5a_17a_m22Col
      m5a_17a_hsI m5a_17a_hσI m5a_17a_heI
      4 40 1
      497 64 (m5a_17a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_119 <|
  hr
private theorem m5a_17a_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17a_m11 m5a_17a_m12 m5a_17a_m22
      m5a_17a_m11Col m5a_17a_m12Col m5a_17a_m22Col
      m5a_17a_hsI m5a_17a_hσI m5a_17a_heI
      4 40 1
      1351 64 m5a_17a_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_17a_ev4_137 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5a_17a_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_17a_m11 m5a_17a_m12 m5a_17a_m22
      m5a_17a_m11Col m5a_17a_m12Col m5a_17a_m22Col
      m5a_17a_hsI m5a_17a_hσI m5a_17a_heI
      4 40 1
      5 1 m5a_17a_ev4_boxes = true :=
  m5a_17a_ev4_ok_s0 <|
  m5a_17a_ev4_ok_s1 <|
  m5a_17a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
