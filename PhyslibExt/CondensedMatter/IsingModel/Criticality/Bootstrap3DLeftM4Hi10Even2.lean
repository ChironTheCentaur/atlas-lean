/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi10Core

/-!
# Mixed Even Chunk 2 for `[0.5085,0.509]x[1.255,1.2625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m4hi_10` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_10_ev4_0 :
    m4hi_10_evBoxOk 4 ⟨320, 321, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_1 :
    m4hi_10_evBoxOk 4 ⟨321, 323, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_2 :
    m4hi_10_evBoxOk 4 ⟨323, 325, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_3 :
    m4hi_10_evBoxOk 4 ⟨325, 329, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_4 :
    m4hi_10_evBoxOk 4 ⟨329, 333, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_5 :
    m4hi_10_evBoxOk 4 ⟨333, 337, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_6 :
    m4hi_10_evBoxOk 4 ⟨337, 341, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_7 :
    m4hi_10_evBoxOk 4 ⟨341, 345, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_8 :
    m4hi_10_evBoxOk 4 ⟨345, 349, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_9 :
    m4hi_10_evBoxOk 4 ⟨349, 353, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_10 :
    m4hi_10_evBoxOk 4 ⟨353, 357, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_11 :
    m4hi_10_evBoxOk 4 ⟨357, 361, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_12 :
    m4hi_10_evBoxOk 4 ⟨361, 365, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_13 :
    m4hi_10_evBoxOk 4 ⟨365, 369, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_14 :
    m4hi_10_evBoxOk 4 ⟨369, 373, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_15 :
    m4hi_10_evBoxOk 4 ⟨373, 377, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_16 :
    m4hi_10_evBoxOk 4 ⟨377, 381, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_17 :
    m4hi_10_evBoxOk 4 ⟨381, 385, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_18 :
    m4hi_10_evBoxOk 4 ⟨385, 389, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_19 :
    m4hi_10_evBoxOk 4 ⟨389, 393, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_20 :
    m4hi_10_evBoxOk 4 ⟨393, 397, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_21 :
    m4hi_10_evBoxOk 4 ⟨397, 401, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_22 :
    m4hi_10_evBoxOk 4 ⟨401, 405, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_23 :
    m4hi_10_evBoxOk 4 ⟨405, 409, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_24 :
    m4hi_10_evBoxOk 4 ⟨409, 413, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_25 :
    m4hi_10_evBoxOk 4 ⟨413, 417, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_26 :
    m4hi_10_evBoxOk 4 ⟨417, 421, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_27 :
    m4hi_10_evBoxOk 4 ⟨421, 425, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_28 :
    m4hi_10_evBoxOk 4 ⟨425, 429, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_29 :
    m4hi_10_evBoxOk 4 ⟨429, 433, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_30 :
    m4hi_10_evBoxOk 4 ⟨433, 437, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_31 :
    m4hi_10_evBoxOk 4 ⟨437, 441, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_32 :
    m4hi_10_evBoxOk 4 ⟨441, 445, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_33 :
    m4hi_10_evBoxOk 4 ⟨445, 449, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_34 :
    m4hi_10_evBoxOk 4 ⟨449, 453, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_35 :
    m4hi_10_evBoxOk 4 ⟨453, 457, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_36 :
    m4hi_10_evBoxOk 4 ⟨457, 461, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_37 :
    m4hi_10_evBoxOk 4 ⟨461, 465, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_38 :
    m4hi_10_evBoxOk 4 ⟨465, 467, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_39 :
    m4hi_10_evBoxOk 4 ⟨467, 469, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_40 :
    m4hi_10_evBoxOk 4 ⟨469, 471, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_41 :
    m4hi_10_evBoxOk 4 ⟨471, 473, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_42 :
    m4hi_10_evBoxOk 4 ⟨473, 475, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_43 :
    m4hi_10_evBoxOk 4 ⟨475, 477, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_44 :
    m4hi_10_evBoxOk 4 ⟨477, 479, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_45 :
    m4hi_10_evBoxOk 4 ⟨479, 481, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_46 :
    m4hi_10_evBoxOk 4 ⟨481, 483, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_47 :
    m4hi_10_evBoxOk 4 ⟨483, 485, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_48 :
    m4hi_10_evBoxOk 4 ⟨485, 487, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_49 :
    m4hi_10_evBoxOk 4 ⟨487, 489, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_50 :
    m4hi_10_evBoxOk 4 ⟨489, 491, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_51 :
    m4hi_10_evBoxOk 4 ⟨491, 493, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_52 :
    m4hi_10_evBoxOk 4 ⟨493, 495, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_53 :
    m4hi_10_evBoxOk 4 ⟨495, 497, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_54 :
    m4hi_10_evBoxOk 4 ⟨497, 499, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_55 :
    m4hi_10_evBoxOk 4 ⟨499, 503, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_56 :
    m4hi_10_evBoxOk 4 ⟨503, 507, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_57 :
    m4hi_10_evBoxOk 4 ⟨507, 511, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_58 :
    m4hi_10_evBoxOk 4 ⟨511, 515, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_59 :
    m4hi_10_evBoxOk 4 ⟨515, 519, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_60 :
    m4hi_10_evBoxOk 4 ⟨519, 523, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_61 :
    m4hi_10_evBoxOk 4 ⟨523, 527, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_62 :
    m4hi_10_evBoxOk 4 ⟨527, 531, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_63 :
    m4hi_10_evBoxOk 4 ⟨531, 535, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_64 :
    m4hi_10_evBoxOk 4 ⟨535, 539, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_65 :
    m4hi_10_evBoxOk 4 ⟨539, 543, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_66 :
    m4hi_10_evBoxOk 4 ⟨543, 551, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_67 :
    m4hi_10_evBoxOk 4 ⟨551, 559, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_68 :
    m4hi_10_evBoxOk 4 ⟨559, 567, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_69 :
    m4hi_10_evBoxOk 4 ⟨567, 575, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_70 :
    m4hi_10_evBoxOk 4 ⟨575, 583, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_71 :
    m4hi_10_evBoxOk 4 ⟨583, 591, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_72 :
    m4hi_10_evBoxOk 4 ⟨591, 599, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_73 :
    m4hi_10_evBoxOk 4 ⟨599, 607, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_74 :
    m4hi_10_evBoxOk 4 ⟨607, 615, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_75 :
    m4hi_10_evBoxOk 4 ⟨615, 623, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_76 :
    m4hi_10_evBoxOk 4 ⟨623, 631, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_77 :
    m4hi_10_evBoxOk 4 ⟨631, 639, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_78 :
    m4hi_10_evBoxOk 4 ⟨639, 655, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_79 :
    m4hi_10_evBoxOk 4 ⟨655, 671, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_80 :
    m4hi_10_evBoxOk 4 ⟨671, 687, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_81 :
    m4hi_10_evBoxOk 4 ⟨687, 703, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_82 :
    m4hi_10_evBoxOk 4 ⟨703, 719, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_83 :
    m4hi_10_evBoxOk 4 ⟨719, 735, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_84 :
    m4hi_10_evBoxOk 4 ⟨735, 751, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_85 :
    m4hi_10_evBoxOk 4 ⟨751, 767, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_86 :
    m4hi_10_evBoxOk 4 ⟨767, 783, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_87 :
    m4hi_10_evBoxOk 4 ⟨783, 799, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_88 :
    m4hi_10_evBoxOk 4 ⟨799, 815, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_89 :
    m4hi_10_evBoxOk 4 ⟨815, 831, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_90 :
    m4hi_10_evBoxOk 4 ⟨831, 847, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_91 :
    m4hi_10_evBoxOk 4 ⟨847, 863, 64, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_92 :
    m4hi_10_evBoxOk 4 ⟨863, 895, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_93 :
    m4hi_10_evBoxOk 4 ⟨895, 927, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_94 :
    m4hi_10_evBoxOk 4 ⟨927, 959, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_95 :
    m4hi_10_evBoxOk 4 ⟨959, 991, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_96 :
    m4hi_10_evBoxOk 4 ⟨991, 1023, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_97 :
    m4hi_10_evBoxOk 4 ⟨1023, 1055, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_98 :
    m4hi_10_evBoxOk 4 ⟨1055, 1087, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_99 :
    m4hi_10_evBoxOk 4 ⟨1087, 1119, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_100 :
    m4hi_10_evBoxOk 4 ⟨1119, 1151, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_101 :
    m4hi_10_evBoxOk 4 ⟨1151, 1183, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_102 :
    m4hi_10_evBoxOk 4 ⟨1183, 1215, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_103 :
    m4hi_10_evBoxOk 4 ⟨1215, 1247, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_104 :
    m4hi_10_evBoxOk 4 ⟨1247, 1279, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_105 :
    m4hi_10_evBoxOk 4 ⟨1279, 1311, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_106 :
    m4hi_10_evBoxOk 4 ⟨1311, 1343, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_107 :
    m4hi_10_evBoxOk 4 ⟨1343, 1407, 64, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_108 :
    m4hi_10_evBoxOk 4 ⟨1407, 1471, 64, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_109 :
    m4hi_10_evBoxOk 4 ⟨1471, 1535, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_110 :
    m4hi_10_evBoxOk 4 ⟨1535, 1599, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_111 :
    m4hi_10_evBoxOk 4 ⟨1599, 1663, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_112 :
    m4hi_10_evBoxOk 4 ⟨1663, 1727, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_113 :
    m4hi_10_evBoxOk 4 ⟨1727, 1791, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_114 :
    m4hi_10_evBoxOk 4 ⟨1791, 1855, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_115 :
    m4hi_10_evBoxOk 4 ⟨1855, 1919, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_116 :
    m4hi_10_evBoxOk 4 ⟨1919, 1983, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_117 :
    m4hi_10_evBoxOk 4 ⟨1983, 2047, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_118 :
    m4hi_10_evBoxOk 4 ⟨2047, 2111, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_119 :
    m4hi_10_evBoxOk 4 ⟨2111, 2175, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_120 :
    m4hi_10_evBoxOk 4 ⟨2175, 2239, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_121 :
    m4hi_10_evBoxOk 4 ⟨2239, 2303, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_122 :
    m4hi_10_evBoxOk 4 ⟨2303, 2367, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_123 :
    m4hi_10_evBoxOk 4 ⟨2367, 2431, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_124 :
    m4hi_10_evBoxOk 4 ⟨2431, 2559, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_125 :
    m4hi_10_evBoxOk 4 ⟨2559, 2560, 64, 1, 0, 0⟩ = true := by
  decide +kernel
private theorem m4hi_10_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_10_m11 m4hi_10_m12 m4hi_10_m22
      m4hi_10_m11Col m4hi_10_m12Col m4hi_10_m22Col
      m4hi_10_hsI m4hi_10_hσI m4hi_10_heI
      4 40 1
      519 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_10_m11 m4hi_10_m12 m4hi_10_m22
      m4hi_10_m11Col m4hi_10_m12Col m4hi_10_m22Col
      m4hi_10_hsI m4hi_10_hσI m4hi_10_heI
      4 40 1
      5 1 (m4hi_10_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_59 <|
  hr
private theorem m4hi_10_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_10_m11 m4hi_10_m12 m4hi_10_m22
      m4hi_10_m11Col m4hi_10_m12Col m4hi_10_m22Col
      m4hi_10_hsI m4hi_10_hσI m4hi_10_heI
      4 40 1
      2175 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_10_m11 m4hi_10_m12 m4hi_10_m22
      m4hi_10_m11Col m4hi_10_m12Col m4hi_10_m22Col
      m4hi_10_hsI m4hi_10_hσI m4hi_10_heI
      4 40 1
      519 64 (m4hi_10_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_119 <|
  hr
private theorem m4hi_10_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_10_m11 m4hi_10_m12 m4hi_10_m22
      m4hi_10_m11Col m4hi_10_m12Col m4hi_10_m22Col
      m4hi_10_hsI m4hi_10_hσI m4hi_10_heI
      4 40 1
      2175 64 m4hi_10_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m4hi_10_ev4_125 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m4hi_10_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_10_m11 m4hi_10_m12 m4hi_10_m22
      m4hi_10_m11Col m4hi_10_m12Col m4hi_10_m22Col
      m4hi_10_hsI m4hi_10_hσI m4hi_10_heI
      4 40 1
      5 1 m4hi_10_ev4_boxes = true :=
  m4hi_10_ev4_ok_s0 <|
  m4hi_10_ev4_ok_s1 <|
  m4hi_10_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
