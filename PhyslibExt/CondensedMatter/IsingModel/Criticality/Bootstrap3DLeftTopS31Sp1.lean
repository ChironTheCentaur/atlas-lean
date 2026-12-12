/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS31Core

/-!
# Single Spin Chunk 1 for `[0.5075, 0.5085] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS31` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS31_sp4_0 :
    ltS31_boxOk 4 ⟨1280, 1281, 256, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_1 :
    ltS31_boxOk 4 ⟨1281, 1282, 256, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_2 :
    ltS31_boxOk 4 ⟨1282, 1283, 256, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_3 :
    ltS31_boxOk 4 ⟨1283, 1284, 256, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_4 :
    ltS31_boxOk 4 ⟨642, 643, 128, 34, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_5 :
    ltS31_boxOk 4 ⟨643, 644, 128, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_6 :
    ltS31_boxOk 4 ⟨644, 645, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_7 :
    ltS31_boxOk 4 ⟨645, 646, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_8 :
    ltS31_boxOk 4 ⟨323, 324, 64, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_9 :
    ltS31_boxOk 4 ⟨324, 325, 64, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_10 :
    ltS31_boxOk 4 ⟨325, 326, 64, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_11 :
    ltS31_boxOk 4 ⟨326, 327, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_12 :
    ltS31_boxOk 4 ⟨327, 329, 64, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_13 :
    ltS31_boxOk 4 ⟨329, 331, 64, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_14 :
    ltS31_boxOk 4 ⟨331, 333, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_15 :
    ltS31_boxOk 4 ⟨333, 335, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_16 :
    ltS31_boxOk 4 ⟨335, 337, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_17 :
    ltS31_boxOk 4 ⟨337, 339, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_18 :
    ltS31_boxOk 4 ⟨339, 341, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_19 :
    ltS31_boxOk 4 ⟨341, 345, 64, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_20 :
    ltS31_boxOk 4 ⟨345, 349, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_21 :
    ltS31_boxOk 4 ⟨349, 353, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_22 :
    ltS31_boxOk 4 ⟨353, 357, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_23 :
    ltS31_boxOk 4 ⟨357, 361, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_24 :
    ltS31_boxOk 4 ⟨361, 365, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_25 :
    ltS31_boxOk 4 ⟨365, 369, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_26 :
    ltS31_boxOk 4 ⟨369, 373, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_27 :
    ltS31_boxOk 4 ⟨373, 377, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_28 :
    ltS31_boxOk 4 ⟨377, 381, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_29 :
    ltS31_boxOk 4 ⟨381, 385, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_30 :
    ltS31_boxOk 4 ⟨385, 389, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_31 :
    ltS31_boxOk 4 ⟨389, 393, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_32 :
    ltS31_boxOk 4 ⟨393, 397, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_33 :
    ltS31_boxOk 4 ⟨397, 401, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_34 :
    ltS31_boxOk 4 ⟨401, 405, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_35 :
    ltS31_boxOk 4 ⟨405, 409, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_36 :
    ltS31_boxOk 4 ⟨409, 413, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_37 :
    ltS31_boxOk 4 ⟨413, 417, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_38 :
    ltS31_boxOk 4 ⟨417, 421, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_39 :
    ltS31_boxOk 4 ⟨421, 425, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_40 :
    ltS31_boxOk 4 ⟨425, 429, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_41 :
    ltS31_boxOk 4 ⟨429, 433, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_42 :
    ltS31_boxOk 4 ⟨433, 437, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_43 :
    ltS31_boxOk 4 ⟨437, 441, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_44 :
    ltS31_boxOk 4 ⟨441, 445, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_45 :
    ltS31_boxOk 4 ⟨445, 449, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_46 :
    ltS31_boxOk 4 ⟨449, 453, 64, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_47 :
    ltS31_boxOk 4 ⟨453, 455, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_48 :
    ltS31_boxOk 4 ⟨455, 457, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_49 :
    ltS31_boxOk 4 ⟨457, 459, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_50 :
    ltS31_boxOk 4 ⟨459, 461, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_51 :
    ltS31_boxOk 4 ⟨461, 463, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_52 :
    ltS31_boxOk 4 ⟨463, 465, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_53 :
    ltS31_boxOk 4 ⟨465, 467, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_54 :
    ltS31_boxOk 4 ⟨467, 469, 64, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_55 :
    ltS31_boxOk 4 ⟨469, 470, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_56 :
    ltS31_boxOk 4 ⟨470, 471, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_57 :
    ltS31_boxOk 4 ⟨471, 472, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_58 :
    ltS31_boxOk 4 ⟨472, 473, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_59 :
    ltS31_boxOk 4 ⟨473, 474, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_60 :
    ltS31_boxOk 4 ⟨474, 475, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_61 :
    ltS31_boxOk 4 ⟨475, 476, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_62 :
    ltS31_boxOk 4 ⟨476, 477, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_63 :
    ltS31_boxOk 4 ⟨477, 478, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_64 :
    ltS31_boxOk 4 ⟨478, 479, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_65 :
    ltS31_boxOk 4 ⟨479, 480, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_66 :
    ltS31_boxOk 4 ⟨240, 241, 32, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_67 :
    ltS31_boxOk 4 ⟨241, 242, 32, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_68 :
    ltS31_boxOk 4 ⟨242, 243, 32, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_69 :
    ltS31_boxOk 4 ⟨243, 244, 32, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_70 :
    ltS31_boxOk 4 ⟨244, 245, 32, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_71 :
    ltS31_boxOk 4 ⟨245, 246, 32, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_72 :
    ltS31_boxOk 4 ⟨246, 247, 32, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_73 :
    ltS31_boxOk 4 ⟨247, 249, 32, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_74 :
    ltS31_boxOk 4 ⟨249, 251, 32, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_75 :
    ltS31_boxOk 4 ⟨251, 253, 32, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_76 :
    ltS31_boxOk 4 ⟨253, 255, 32, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_77 :
    ltS31_boxOk 4 ⟨255, 257, 32, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_78 :
    ltS31_boxOk 4 ⟨257, 259, 32, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_79 :
    ltS31_boxOk 4 ⟨259, 261, 32, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_80 :
    ltS31_boxOk 4 ⟨261, 263, 32, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_81 :
    ltS31_boxOk 4 ⟨263, 267, 32, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_82 :
    ltS31_boxOk 4 ⟨267, 271, 32, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_83 :
    ltS31_boxOk 4 ⟨271, 275, 32, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_84 :
    ltS31_boxOk 4 ⟨275, 279, 32, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_85 :
    ltS31_boxOk 4 ⟨279, 283, 32, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_86 :
    ltS31_boxOk 4 ⟨283, 287, 32, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_87 :
    ltS31_boxOk 4 ⟨287, 291, 32, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_88 :
    ltS31_boxOk 4 ⟨291, 295, 32, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_89 :
    ltS31_boxOk 4 ⟨295, 299, 32, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_90 :
    ltS31_boxOk 4 ⟨299, 307, 32, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_91 :
    ltS31_boxOk 4 ⟨307, 315, 32, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_92 :
    ltS31_boxOk 4 ⟨315, 323, 32, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_93 :
    ltS31_boxOk 4 ⟨323, 331, 32, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_94 :
    ltS31_boxOk 4 ⟨331, 339, 32, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_95 :
    ltS31_boxOk 4 ⟨339, 347, 32, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_96 :
    ltS31_boxOk 4 ⟨347, 355, 32, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_97 :
    ltS31_boxOk 4 ⟨355, 363, 32, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_98 :
    ltS31_boxOk 4 ⟨363, 371, 32, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_99 :
    ltS31_boxOk 4 ⟨371, 379, 32, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_100 :
    ltS31_boxOk 4 ⟨379, 395, 32, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_101 :
    ltS31_boxOk 4 ⟨395, 411, 32, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_102 :
    ltS31_boxOk 4 ⟨411, 427, 32, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_103 :
    ltS31_boxOk 4 ⟨427, 443, 32, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_104 :
    ltS31_boxOk 4 ⟨443, 459, 32, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_105 :
    ltS31_boxOk 4 ⟨459, 475, 32, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_106 :
    ltS31_boxOk 4 ⟨475, 491, 32, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_107 :
    ltS31_boxOk 4 ⟨491, 507, 32, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_108 :
    ltS31_boxOk 4 ⟨507, 523, 32, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_109 :
    ltS31_boxOk 4 ⟨523, 539, 32, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_110 :
    ltS31_boxOk 4 ⟨539, 555, 32, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_111 :
    ltS31_boxOk 4 ⟨555, 571, 32, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_112 :
    ltS31_boxOk 4 ⟨571, 603, 32, 28, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_113 :
    ltS31_boxOk 4 ⟨603, 635, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_114 :
    ltS31_boxOk 4 ⟨635, 667, 32, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_115 :
    ltS31_boxOk 4 ⟨667, 699, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_116 :
    ltS31_boxOk 4 ⟨699, 731, 32, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_117 :
    ltS31_boxOk 4 ⟨731, 763, 32, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_118 :
    ltS31_boxOk 4 ⟨763, 795, 32, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_119 :
    ltS31_boxOk 4 ⟨795, 827, 32, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_120 :
    ltS31_boxOk 4 ⟨827, 859, 32, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_121 :
    ltS31_boxOk 4 ⟨859, 891, 32, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_122 :
    ltS31_boxOk 4 ⟨891, 923, 32, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_123 :
    ltS31_boxOk 4 ⟨923, 955, 32, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_124 :
    ltS31_boxOk 4 ⟨955, 987, 32, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_125 :
    ltS31_boxOk 4 ⟨987, 1051, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_126 :
    ltS31_boxOk 4 ⟨1051, 1115, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_127 :
    ltS31_boxOk 4 ⟨1115, 1179, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_128 :
    ltS31_boxOk 4 ⟨1179, 1243, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_129 :
    ltS31_boxOk 4 ⟨1243, 1307, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_130 :
    ltS31_boxOk 4 ⟨1307, 1371, 32, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_131 :
    ltS31_boxOk 4 ⟨1371, 1435, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_132 :
    ltS31_boxOk 4 ⟨1435, 1499, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_133 :
    ltS31_boxOk 4 ⟨1499, 1563, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_134 :
    ltS31_boxOk 4 ⟨1563, 1627, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_135 :
    ltS31_boxOk 4 ⟨1627, 1691, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_136 :
    ltS31_boxOk 4 ⟨1691, 1755, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_137 :
    ltS31_boxOk 4 ⟨1755, 1819, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_138 :
    ltS31_boxOk 4 ⟨1819, 1947, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_139 :
    ltS31_boxOk 4 ⟨1947, 2075, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_140 :
    ltS31_boxOk 4 ⟨4150, 4379, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_141 :
    ltS31_boxOk 4 ⟨4379, 4608, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS31_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      4 72 1
      474 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      4 72 1
      5 1 (ltS31_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_59 <|
  hr
private theorem ltS31_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      4 72 1
      827 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      4 72 1
      474 64 (ltS31_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_119 <|
  hr
private theorem ltS31_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      4 72 1
      827 32 ltS31_sp4_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS31_sp4_141 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS31_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS31_m11 ltS31_m11Col ltS31_hsI
      4 72 1
      5 1 ltS31_sp4_boxes = true :=
  ltS31_sp4_ok_s0 <|
  ltS31_sp4_ok_s1 <|
  ltS31_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
