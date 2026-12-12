/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM200Core

/-!
# Mixed Even Continuum Chunk 2 for `[0.5030, 0.5045] x [1.0900, 1.1025]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm200` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm200_ev4_0 :
    lm200_evBoxOk 4 ⟨160, 161, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_1 :
    lm200_evBoxOk 4 ⟨161, 162, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_2 :
    lm200_evBoxOk 4 ⟨81, 82, 16, 18, 7, 2⟩ = true := by
  decide +kernel
private theorem lm200_ev4_3 :
    lm200_evBoxOk 4 ⟨82, 83, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_4 :
    lm200_evBoxOk 4 ⟨83, 84, 16, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_5 :
    lm200_evBoxOk 4 ⟨168, 169, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_6 :
    lm200_evBoxOk 4 ⟨169, 170, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_7 :
    lm200_evBoxOk 4 ⟨170, 171, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_8 :
    lm200_evBoxOk 4 ⟨171, 172, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_9 :
    lm200_evBoxOk 4 ⟨172, 173, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_10 :
    lm200_evBoxOk 4 ⟨173, 174, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_11 :
    lm200_evBoxOk 4 ⟨174, 175, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_12 :
    lm200_evBoxOk 4 ⟨175, 176, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_13 :
    lm200_evBoxOk 4 ⟨176, 177, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_14 :
    lm200_evBoxOk 4 ⟨177, 178, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_15 :
    lm200_evBoxOk 4 ⟨178, 179, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_16 :
    lm200_evBoxOk 4 ⟨179, 180, 32, 18, 8, 2⟩ = true := by
  decide +kernel
private theorem lm200_ev4_17 :
    lm200_evBoxOk 4 ⟨360, 361, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_18 :
    lm200_evBoxOk 4 ⟨361, 362, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_19 :
    lm200_evBoxOk 4 ⟨362, 363, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_20 :
    lm200_evBoxOk 4 ⟨363, 364, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_21 :
    lm200_evBoxOk 4 ⟨364, 365, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_22 :
    lm200_evBoxOk 4 ⟨365, 366, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_23 :
    lm200_evBoxOk 4 ⟨366, 367, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_24 :
    lm200_evBoxOk 4 ⟨367, 368, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_25 :
    lm200_evBoxOk 4 ⟨368, 369, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_26 :
    lm200_evBoxOk 4 ⟨369, 371, 64, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_27 :
    lm200_evBoxOk 4 ⟨371, 373, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_28 :
    lm200_evBoxOk 4 ⟨373, 375, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_29 :
    lm200_evBoxOk 4 ⟨375, 377, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_30 :
    lm200_evBoxOk 4 ⟨377, 379, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_31 :
    lm200_evBoxOk 4 ⟨379, 381, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_32 :
    lm200_evBoxOk 4 ⟨381, 383, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_33 :
    lm200_evBoxOk 4 ⟨383, 385, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_34 :
    lm200_evBoxOk 4 ⟨385, 387, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_35 :
    lm200_evBoxOk 4 ⟨387, 389, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_36 :
    lm200_evBoxOk 4 ⟨389, 391, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_37 :
    lm200_evBoxOk 4 ⟨391, 393, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_38 :
    lm200_evBoxOk 4 ⟨393, 395, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_39 :
    lm200_evBoxOk 4 ⟨395, 397, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_40 :
    lm200_evBoxOk 4 ⟨397, 399, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_41 :
    lm200_evBoxOk 4 ⟨399, 401, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_42 :
    lm200_evBoxOk 4 ⟨401, 405, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_43 :
    lm200_evBoxOk 4 ⟨405, 409, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_44 :
    lm200_evBoxOk 4 ⟨409, 413, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_45 :
    lm200_evBoxOk 4 ⟨413, 417, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_46 :
    lm200_evBoxOk 4 ⟨417, 421, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_47 :
    lm200_evBoxOk 4 ⟨421, 425, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_48 :
    lm200_evBoxOk 4 ⟨425, 429, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_49 :
    lm200_evBoxOk 4 ⟨429, 433, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_50 :
    lm200_evBoxOk 4 ⟨433, 437, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_51 :
    lm200_evBoxOk 4 ⟨437, 441, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_52 :
    lm200_evBoxOk 4 ⟨441, 445, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_53 :
    lm200_evBoxOk 4 ⟨445, 449, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_54 :
    lm200_evBoxOk 4 ⟨449, 453, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_55 :
    lm200_evBoxOk 4 ⟨453, 457, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_56 :
    lm200_evBoxOk 4 ⟨457, 461, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_57 :
    lm200_evBoxOk 4 ⟨461, 465, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_58 :
    lm200_evBoxOk 4 ⟨465, 469, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_59 :
    lm200_evBoxOk 4 ⟨469, 473, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_60 :
    lm200_evBoxOk 4 ⟨473, 477, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_61 :
    lm200_evBoxOk 4 ⟨477, 481, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_62 :
    lm200_evBoxOk 4 ⟨481, 485, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_63 :
    lm200_evBoxOk 4 ⟨485, 489, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_64 :
    lm200_evBoxOk 4 ⟨489, 493, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_65 :
    lm200_evBoxOk 4 ⟨493, 497, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_66 :
    lm200_evBoxOk 4 ⟨497, 501, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_67 :
    lm200_evBoxOk 4 ⟨501, 505, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_68 :
    lm200_evBoxOk 4 ⟨505, 509, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_69 :
    lm200_evBoxOk 4 ⟨509, 513, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_70 :
    lm200_evBoxOk 4 ⟨513, 517, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_71 :
    lm200_evBoxOk 4 ⟨517, 521, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_72 :
    lm200_evBoxOk 4 ⟨521, 525, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_73 :
    lm200_evBoxOk 4 ⟨525, 529, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_74 :
    lm200_evBoxOk 4 ⟨529, 533, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_75 :
    lm200_evBoxOk 4 ⟨533, 537, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_76 :
    lm200_evBoxOk 4 ⟨537, 541, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_77 :
    lm200_evBoxOk 4 ⟨541, 549, 64, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_78 :
    lm200_evBoxOk 4 ⟨549, 557, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_79 :
    lm200_evBoxOk 4 ⟨557, 565, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_80 :
    lm200_evBoxOk 4 ⟨565, 573, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_81 :
    lm200_evBoxOk 4 ⟨573, 581, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_82 :
    lm200_evBoxOk 4 ⟨581, 589, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_83 :
    lm200_evBoxOk 4 ⟨589, 597, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_84 :
    lm200_evBoxOk 4 ⟨597, 605, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_85 :
    lm200_evBoxOk 4 ⟨605, 613, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_86 :
    lm200_evBoxOk 4 ⟨613, 621, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_87 :
    lm200_evBoxOk 4 ⟨621, 629, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_88 :
    lm200_evBoxOk 4 ⟨629, 637, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_89 :
    lm200_evBoxOk 4 ⟨637, 645, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_90 :
    lm200_evBoxOk 4 ⟨645, 653, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_91 :
    lm200_evBoxOk 4 ⟨653, 661, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_92 :
    lm200_evBoxOk 4 ⟨661, 669, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_93 :
    lm200_evBoxOk 4 ⟨669, 677, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_94 :
    lm200_evBoxOk 4 ⟨677, 685, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_95 :
    lm200_evBoxOk 4 ⟨685, 701, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_96 :
    lm200_evBoxOk 4 ⟨701, 717, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_97 :
    lm200_evBoxOk 4 ⟨717, 733, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_98 :
    lm200_evBoxOk 4 ⟨733, 749, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_99 :
    lm200_evBoxOk 4 ⟨749, 765, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_100 :
    lm200_evBoxOk 4 ⟨765, 781, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_101 :
    lm200_evBoxOk 4 ⟨781, 797, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_102 :
    lm200_evBoxOk 4 ⟨797, 813, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_103 :
    lm200_evBoxOk 4 ⟨813, 829, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_104 :
    lm200_evBoxOk 4 ⟨829, 845, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_105 :
    lm200_evBoxOk 4 ⟨845, 861, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_106 :
    lm200_evBoxOk 4 ⟨861, 877, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_107 :
    lm200_evBoxOk 4 ⟨877, 893, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_108 :
    lm200_evBoxOk 4 ⟨893, 909, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_109 :
    lm200_evBoxOk 4 ⟨909, 925, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_110 :
    lm200_evBoxOk 4 ⟨925, 941, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_111 :
    lm200_evBoxOk 4 ⟨941, 973, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_112 :
    lm200_evBoxOk 4 ⟨973, 1005, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_113 :
    lm200_evBoxOk 4 ⟨1005, 1037, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_114 :
    lm200_evBoxOk 4 ⟨1037, 1069, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_115 :
    lm200_evBoxOk 4 ⟨1069, 1101, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_116 :
    lm200_evBoxOk 4 ⟨1101, 1133, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_117 :
    lm200_evBoxOk 4 ⟨1133, 1165, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_118 :
    lm200_evBoxOk 4 ⟨1165, 1197, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_119 :
    lm200_evBoxOk 4 ⟨1197, 1229, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_120 :
    lm200_evBoxOk 4 ⟨1229, 1261, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_121 :
    lm200_evBoxOk 4 ⟨1261, 1293, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_122 :
    lm200_evBoxOk 4 ⟨1293, 1325, 64, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_123 :
    lm200_evBoxOk 4 ⟨1325, 1357, 64, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_124 :
    lm200_evBoxOk 4 ⟨1357, 1389, 64, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_125 :
    lm200_evBoxOk 4 ⟨1389, 1421, 64, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_126 :
    lm200_evBoxOk 4 ⟨1421, 1453, 64, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_127 :
    lm200_evBoxOk 4 ⟨1453, 1517, 64, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_128 :
    lm200_evBoxOk 4 ⟨1517, 1581, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_129 :
    lm200_evBoxOk 4 ⟨1581, 1645, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_130 :
    lm200_evBoxOk 4 ⟨1645, 1709, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_131 :
    lm200_evBoxOk 4 ⟨1709, 1773, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_132 :
    lm200_evBoxOk 4 ⟨1773, 1837, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm200_ev4_133 :
    lm200_evBoxOk 4 ⟨1837, 1901, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev4_134 :
    lm200_evBoxOk 4 ⟨1901, 1965, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev4_135 :
    lm200_evBoxOk 4 ⟨1965, 2029, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev4_136 :
    lm200_evBoxOk 4 ⟨2029, 2093, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev4_137 :
    lm200_evBoxOk 4 ⟨2093, 2157, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev4_138 :
    lm200_evBoxOk 4 ⟨2157, 2221, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev4_139 :
    lm200_evBoxOk 4 ⟨2221, 2285, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev4_140 :
    lm200_evBoxOk 4 ⟨2285, 2349, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev4_141 :
    lm200_evBoxOk 4 ⟨2349, 2413, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev4_142 :
    lm200_evBoxOk 4 ⟨2413, 2477, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev4_143 :
    lm200_evBoxOk 4 ⟨2477, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm200_ev4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_m11 lm200_m12 lm200_m22
      lm200_m11Col lm200_m12Col lm200_m22Col
      lm200_hsI lm200_hσI lm200_heI
      4 40 1
      473 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_m11 lm200_m12 lm200_m22
      lm200_m11Col lm200_m12Col lm200_m22Col
      lm200_hsI lm200_hσI lm200_heI
      4 40 1
      5 1 (lm200_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_59 <|
  hr
private theorem lm200_ev4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_m11 lm200_m12 lm200_m22
      lm200_m11Col lm200_m12Col lm200_m22Col
      lm200_hsI lm200_hσI lm200_heI
      4 40 1
      1229 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_m11 lm200_m12 lm200_m22
      lm200_m11Col lm200_m12Col lm200_m22Col
      lm200_hsI lm200_hσI lm200_heI
      4 40 1
      473 64 (lm200_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_119 <|
  hr
private theorem lm200_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_m11 lm200_m12 lm200_m22
      lm200_m11Col lm200_m12Col lm200_m22Col
      lm200_hsI lm200_hσI lm200_heI
      4 40 1
      1229 64 lm200_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm200_ev4_143 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm200_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm200_m11 lm200_m12 lm200_m22
      lm200_m11Col lm200_m12Col lm200_m22Col
      lm200_hsI lm200_hσI lm200_heI
      4 40 1
      5 1 lm200_ev4_boxes = true :=
  lm200_ev4_ok_s0 <|
  lm200_ev4_ok_s1 <|
  lm200_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
