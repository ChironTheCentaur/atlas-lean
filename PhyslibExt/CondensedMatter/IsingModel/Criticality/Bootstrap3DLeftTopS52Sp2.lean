/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS52Core

/-!
# Single Spin Chunk 2 for `[0.5130, 0.5135] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS52` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS52_sp6_0 :
    ltS52_boxOk 6 ⟨896, 897, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_1 :
    ltS52_boxOk 6 ⟨1794, 1795, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_2 :
    ltS52_boxOk 6 ⟨1795, 1796, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_3 :
    ltS52_boxOk 6 ⟨1796, 1797, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_4 :
    ltS52_boxOk 6 ⟨1797, 1798, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_5 :
    ltS52_boxOk 6 ⟨1798, 1799, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_6 :
    ltS52_boxOk 6 ⟨1799, 1800, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_7 :
    ltS52_boxOk 6 ⟨1800, 1801, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_8 :
    ltS52_boxOk 6 ⟨1801, 1802, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_9 :
    ltS52_boxOk 6 ⟨1802, 1803, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_10 :
    ltS52_boxOk 6 ⟨1803, 1804, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_11 :
    ltS52_boxOk 6 ⟨1804, 1805, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_12 :
    ltS52_boxOk 6 ⟨1805, 1806, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_13 :
    ltS52_boxOk 6 ⟨903, 904, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_14 :
    ltS52_boxOk 6 ⟨904, 905, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_15 :
    ltS52_boxOk 6 ⟨905, 906, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_16 :
    ltS52_boxOk 6 ⟨906, 907, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_17 :
    ltS52_boxOk 6 ⟨907, 908, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_18 :
    ltS52_boxOk 6 ⟨908, 909, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_19 :
    ltS52_boxOk 6 ⟨909, 910, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_20 :
    ltS52_boxOk 6 ⟨910, 911, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_21 :
    ltS52_boxOk 6 ⟨911, 912, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_22 :
    ltS52_boxOk 6 ⟨456, 457, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_23 :
    ltS52_boxOk 6 ⟨457, 458, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_24 :
    ltS52_boxOk 6 ⟨458, 459, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_25 :
    ltS52_boxOk 6 ⟨459, 460, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_26 :
    ltS52_boxOk 6 ⟨460, 461, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_27 :
    ltS52_boxOk 6 ⟨461, 462, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_28 :
    ltS52_boxOk 6 ⟨462, 463, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_29 :
    ltS52_boxOk 6 ⟨463, 464, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_30 :
    ltS52_boxOk 6 ⟨464, 465, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_31 :
    ltS52_boxOk 6 ⟨465, 466, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_32 :
    ltS52_boxOk 6 ⟨466, 467, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_33 :
    ltS52_boxOk 6 ⟨467, 468, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_34 :
    ltS52_boxOk 6 ⟨468, 469, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_35 :
    ltS52_boxOk 6 ⟨469, 471, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_36 :
    ltS52_boxOk 6 ⟨471, 473, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_37 :
    ltS52_boxOk 6 ⟨473, 475, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_38 :
    ltS52_boxOk 6 ⟨475, 477, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_39 :
    ltS52_boxOk 6 ⟨477, 479, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_40 :
    ltS52_boxOk 6 ⟨479, 481, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_41 :
    ltS52_boxOk 6 ⟨481, 483, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_42 :
    ltS52_boxOk 6 ⟨483, 485, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_43 :
    ltS52_boxOk 6 ⟨485, 487, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_44 :
    ltS52_boxOk 6 ⟨487, 489, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_45 :
    ltS52_boxOk 6 ⟨489, 491, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_46 :
    ltS52_boxOk 6 ⟨491, 493, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_47 :
    ltS52_boxOk 6 ⟨493, 495, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_48 :
    ltS52_boxOk 6 ⟨495, 497, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_49 :
    ltS52_boxOk 6 ⟨497, 499, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_50 :
    ltS52_boxOk 6 ⟨499, 501, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_51 :
    ltS52_boxOk 6 ⟨501, 503, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_52 :
    ltS52_boxOk 6 ⟨503, 505, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_53 :
    ltS52_boxOk 6 ⟨505, 507, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_54 :
    ltS52_boxOk 6 ⟨507, 509, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_55 :
    ltS52_boxOk 6 ⟨509, 511, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_56 :
    ltS52_boxOk 6 ⟨511, 513, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_57 :
    ltS52_boxOk 6 ⟨513, 515, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_58 :
    ltS52_boxOk 6 ⟨515, 517, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_59 :
    ltS52_boxOk 6 ⟨517, 519, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_60 :
    ltS52_boxOk 6 ⟨519, 521, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_61 :
    ltS52_boxOk 6 ⟨521, 523, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_62 :
    ltS52_boxOk 6 ⟨523, 525, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_63 :
    ltS52_boxOk 6 ⟨525, 527, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_64 :
    ltS52_boxOk 6 ⟨527, 529, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_65 :
    ltS52_boxOk 6 ⟨529, 531, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_66 :
    ltS52_boxOk 6 ⟨531, 533, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_67 :
    ltS52_boxOk 6 ⟨533, 535, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_68 :
    ltS52_boxOk 6 ⟨535, 537, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_69 :
    ltS52_boxOk 6 ⟨537, 539, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_70 :
    ltS52_boxOk 6 ⟨539, 541, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_71 :
    ltS52_boxOk 6 ⟨541, 543, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_72 :
    ltS52_boxOk 6 ⟨543, 545, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_73 :
    ltS52_boxOk 6 ⟨545, 547, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_74 :
    ltS52_boxOk 6 ⟨547, 549, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_75 :
    ltS52_boxOk 6 ⟨549, 551, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_76 :
    ltS52_boxOk 6 ⟨551, 553, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_77 :
    ltS52_boxOk 6 ⟨553, 555, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_78 :
    ltS52_boxOk 6 ⟨555, 557, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_79 :
    ltS52_boxOk 6 ⟨557, 559, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_80 :
    ltS52_boxOk 6 ⟨559, 561, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_81 :
    ltS52_boxOk 6 ⟨561, 563, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_82 :
    ltS52_boxOk 6 ⟨563, 565, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_83 :
    ltS52_boxOk 6 ⟨565, 567, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_84 :
    ltS52_boxOk 6 ⟨567, 569, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_85 :
    ltS52_boxOk 6 ⟨569, 571, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_86 :
    ltS52_boxOk 6 ⟨571, 573, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_87 :
    ltS52_boxOk 6 ⟨573, 575, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_88 :
    ltS52_boxOk 6 ⟨575, 577, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_89 :
    ltS52_boxOk 6 ⟨577, 579, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_90 :
    ltS52_boxOk 6 ⟨579, 581, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_91 :
    ltS52_boxOk 6 ⟨581, 583, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_92 :
    ltS52_boxOk 6 ⟨583, 585, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_93 :
    ltS52_boxOk 6 ⟨585, 587, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_94 :
    ltS52_boxOk 6 ⟨587, 589, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_95 :
    ltS52_boxOk 6 ⟨589, 591, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_96 :
    ltS52_boxOk 6 ⟨591, 593, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_97 :
    ltS52_boxOk 6 ⟨593, 595, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_98 :
    ltS52_boxOk 6 ⟨595, 597, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_99 :
    ltS52_boxOk 6 ⟨597, 599, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_100 :
    ltS52_boxOk 6 ⟨599, 601, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_101 :
    ltS52_boxOk 6 ⟨601, 603, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_102 :
    ltS52_boxOk 6 ⟨603, 605, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_103 :
    ltS52_boxOk 6 ⟨605, 607, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_104 :
    ltS52_boxOk 6 ⟨607, 608, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_105 :
    ltS52_boxOk 6 ⟨608, 609, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_106 :
    ltS52_boxOk 6 ⟨609, 610, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_107 :
    ltS52_boxOk 6 ⟨610, 611, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_108 :
    ltS52_boxOk 6 ⟨611, 612, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_109 :
    ltS52_boxOk 6 ⟨612, 613, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_110 :
    ltS52_boxOk 6 ⟨613, 614, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_111 :
    ltS52_boxOk 6 ⟨614, 615, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_112 :
    ltS52_boxOk 6 ⟨615, 616, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_113 :
    ltS52_boxOk 6 ⟨616, 617, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_114 :
    ltS52_boxOk 6 ⟨617, 618, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_115 :
    ltS52_boxOk 6 ⟨618, 619, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_116 :
    ltS52_boxOk 6 ⟨619, 620, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_117 :
    ltS52_boxOk 6 ⟨620, 621, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_118 :
    ltS52_boxOk 6 ⟨621, 622, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_119 :
    ltS52_boxOk 6 ⟨622, 623, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_120 :
    ltS52_boxOk 6 ⟨623, 624, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_121 :
    ltS52_boxOk 6 ⟨624, 625, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_122 :
    ltS52_boxOk 6 ⟨625, 626, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_123 :
    ltS52_boxOk 6 ⟨626, 627, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_124 :
    ltS52_boxOk 6 ⟨627, 628, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_125 :
    ltS52_boxOk 6 ⟨628, 629, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_126 :
    ltS52_boxOk 6 ⟨629, 630, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_127 :
    ltS52_boxOk 6 ⟨630, 631, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_128 :
    ltS52_boxOk 6 ⟨631, 632, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_129 :
    ltS52_boxOk 6 ⟨632, 633, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_130 :
    ltS52_boxOk 6 ⟨633, 634, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_131 :
    ltS52_boxOk 6 ⟨634, 635, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_132 :
    ltS52_boxOk 6 ⟨635, 636, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_133 :
    ltS52_boxOk 6 ⟨636, 637, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_134 :
    ltS52_boxOk 6 ⟨637, 639, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_135 :
    ltS52_boxOk 6 ⟨639, 641, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_136 :
    ltS52_boxOk 6 ⟨641, 643, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_137 :
    ltS52_boxOk 6 ⟨643, 645, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_138 :
    ltS52_boxOk 6 ⟨645, 647, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_139 :
    ltS52_boxOk 6 ⟨647, 649, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_140 :
    ltS52_boxOk 6 ⟨649, 651, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_141 :
    ltS52_boxOk 6 ⟨651, 653, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_142 :
    ltS52_boxOk 6 ⟨653, 655, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_143 :
    ltS52_boxOk 6 ⟨655, 657, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_144 :
    ltS52_boxOk 6 ⟨657, 659, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_145 :
    ltS52_boxOk 6 ⟨659, 661, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_146 :
    ltS52_boxOk 6 ⟨661, 663, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_147 :
    ltS52_boxOk 6 ⟨663, 665, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_148 :
    ltS52_boxOk 6 ⟨665, 669, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_149 :
    ltS52_boxOk 6 ⟨669, 673, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_150 :
    ltS52_boxOk 6 ⟨673, 677, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_151 :
    ltS52_boxOk 6 ⟨677, 681, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_152 :
    ltS52_boxOk 6 ⟨681, 685, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_153 :
    ltS52_boxOk 6 ⟨685, 689, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_154 :
    ltS52_boxOk 6 ⟨689, 693, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_155 :
    ltS52_boxOk 6 ⟨693, 697, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_156 :
    ltS52_boxOk 6 ⟨697, 701, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_157 :
    ltS52_boxOk 6 ⟨701, 705, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_158 :
    ltS52_boxOk 6 ⟨705, 709, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_159 :
    ltS52_boxOk 6 ⟨709, 713, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_160 :
    ltS52_boxOk 6 ⟨713, 717, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_161 :
    ltS52_boxOk 6 ⟨717, 721, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_162 :
    ltS52_boxOk 6 ⟨721, 725, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_163 :
    ltS52_boxOk 6 ⟨725, 733, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_164 :
    ltS52_boxOk 6 ⟨733, 741, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_165 :
    ltS52_boxOk 6 ⟨741, 749, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_166 :
    ltS52_boxOk 6 ⟨749, 757, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_167 :
    ltS52_boxOk 6 ⟨757, 765, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_168 :
    ltS52_boxOk 6 ⟨765, 773, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_169 :
    ltS52_boxOk 6 ⟨773, 781, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_170 :
    ltS52_boxOk 6 ⟨781, 789, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_171 :
    ltS52_boxOk 6 ⟨789, 797, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_172 :
    ltS52_boxOk 6 ⟨797, 805, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_173 :
    ltS52_boxOk 6 ⟨805, 813, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_174 :
    ltS52_boxOk 6 ⟨813, 821, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_175 :
    ltS52_boxOk 6 ⟨821, 829, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_176 :
    ltS52_boxOk 6 ⟨829, 837, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_177 :
    ltS52_boxOk 6 ⟨837, 853, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_178 :
    ltS52_boxOk 6 ⟨853, 869, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_179 :
    ltS52_boxOk 6 ⟨869, 885, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_180 :
    ltS52_boxOk 6 ⟨885, 901, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_181 :
    ltS52_boxOk 6 ⟨901, 917, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_182 :
    ltS52_boxOk 6 ⟨917, 933, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_183 :
    ltS52_boxOk 6 ⟨933, 949, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_184 :
    ltS52_boxOk 6 ⟨949, 965, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_185 :
    ltS52_boxOk 6 ⟨965, 981, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_186 :
    ltS52_boxOk 6 ⟨981, 997, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_187 :
    ltS52_boxOk 6 ⟨997, 1013, 64, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_188 :
    ltS52_boxOk 6 ⟨1013, 1029, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_189 :
    ltS52_boxOk 6 ⟨1029, 1045, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_190 :
    ltS52_boxOk 6 ⟨1045, 1077, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_191 :
    ltS52_boxOk 6 ⟨1077, 1109, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_192 :
    ltS52_boxOk 6 ⟨1109, 1141, 64, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_193 :
    ltS52_boxOk 6 ⟨1141, 1173, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_194 :
    ltS52_boxOk 6 ⟨1173, 1205, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_195 :
    ltS52_boxOk 6 ⟨1205, 1237, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_196 :
    ltS52_boxOk 6 ⟨1237, 1269, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_197 :
    ltS52_boxOk 6 ⟨1269, 1301, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_198 :
    ltS52_boxOk 6 ⟨1301, 1333, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_199 :
    ltS52_boxOk 6 ⟨1333, 1365, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_200 :
    ltS52_boxOk 6 ⟨1365, 1397, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_201 :
    ltS52_boxOk 6 ⟨1397, 1429, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_202 :
    ltS52_boxOk 6 ⟨1429, 1493, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_203 :
    ltS52_boxOk 6 ⟨1493, 1557, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_204 :
    ltS52_boxOk 6 ⟨1557, 1621, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_205 :
    ltS52_boxOk 6 ⟨1621, 1685, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_206 :
    ltS52_boxOk 6 ⟨1685, 1749, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_207 :
    ltS52_boxOk 6 ⟨1749, 1813, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_208 :
    ltS52_boxOk 6 ⟨1813, 1877, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_209 :
    ltS52_boxOk 6 ⟨1877, 1941, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_210 :
    ltS52_boxOk 6 ⟨1941, 2005, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_211 :
    ltS52_boxOk 6 ⟨2005, 2069, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_212 :
    ltS52_boxOk 6 ⟨2069, 2133, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_213 :
    ltS52_boxOk 6 ⟨2133, 2261, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_214 :
    ltS52_boxOk 6 ⟨2261, 2389, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_215 :
    ltS52_boxOk 6 ⟨2389, 2517, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_216 :
    ltS52_boxOk 6 ⟨2517, 2645, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_217 :
    ltS52_boxOk 6 ⟨2645, 2773, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_218 :
    ltS52_boxOk 6 ⟨2773, 2901, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_219 :
    ltS52_boxOk 6 ⟨2901, 3029, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_220 :
    ltS52_boxOk 6 ⟨3029, 3157, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_221 :
    ltS52_boxOk 6 ⟨3157, 3285, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_222 :
    ltS52_boxOk 6 ⟨3285, 3413, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_223 :
    ltS52_boxOk 6 ⟨3413, 3541, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_224 :
    ltS52_boxOk 6 ⟨3541, 3797, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_225 :
    ltS52_boxOk 6 ⟨3797, 3840, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS52_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      6 60 1
      519 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      6 60 1
      7 1 (ltS52_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_59 <|
  hr
private theorem ltS52_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      6 60 1
      623 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      6 60 1
      519 64 (ltS52_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_119 <|
  hr
private theorem ltS52_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      6 60 1
      885 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      6 60 1
      623 64 (ltS52_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_179 <|
  hr
private theorem ltS52_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      6 60 1
      885 64 ltS52_sp6_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS52_sp6_225 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS52_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS52_m11 ltS52_m11Col ltS52_hsI
      6 60 1
      7 1 ltS52_sp6_boxes = true :=
  ltS52_sp6_ok_s0 <|
  ltS52_sp6_ok_s1 <|
  ltS52_sp6_ok_s2 <|
  ltS52_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
