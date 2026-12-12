/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS61Core

/-!
# Single Spin Chunk 2 for `[0.51530, 0.51560] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS61` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS61_sp6_0 :
    ltS61_boxOk 6 ⟨896, 897, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_1 :
    ltS61_boxOk 6 ⟨897, 898, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_2 :
    ltS61_boxOk 6 ⟨1796, 1797, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_3 :
    ltS61_boxOk 6 ⟨1797, 1798, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_4 :
    ltS61_boxOk 6 ⟨1798, 1799, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_5 :
    ltS61_boxOk 6 ⟨1799, 1800, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_6 :
    ltS61_boxOk 6 ⟨1800, 1801, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_7 :
    ltS61_boxOk 6 ⟨1801, 1802, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_8 :
    ltS61_boxOk 6 ⟨1802, 1803, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_9 :
    ltS61_boxOk 6 ⟨1803, 1804, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_10 :
    ltS61_boxOk 6 ⟨1804, 1805, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_11 :
    ltS61_boxOk 6 ⟨1805, 1806, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_12 :
    ltS61_boxOk 6 ⟨1806, 1807, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_13 :
    ltS61_boxOk 6 ⟨1807, 1808, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_14 :
    ltS61_boxOk 6 ⟨904, 905, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_15 :
    ltS61_boxOk 6 ⟨905, 906, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_16 :
    ltS61_boxOk 6 ⟨906, 907, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_17 :
    ltS61_boxOk 6 ⟨907, 908, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_18 :
    ltS61_boxOk 6 ⟨908, 909, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_19 :
    ltS61_boxOk 6 ⟨909, 910, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_20 :
    ltS61_boxOk 6 ⟨910, 911, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_21 :
    ltS61_boxOk 6 ⟨911, 912, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_22 :
    ltS61_boxOk 6 ⟨456, 457, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_23 :
    ltS61_boxOk 6 ⟨457, 458, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_24 :
    ltS61_boxOk 6 ⟨458, 459, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_25 :
    ltS61_boxOk 6 ⟨459, 460, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_26 :
    ltS61_boxOk 6 ⟨460, 461, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_27 :
    ltS61_boxOk 6 ⟨461, 462, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_28 :
    ltS61_boxOk 6 ⟨462, 463, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_29 :
    ltS61_boxOk 6 ⟨463, 464, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_30 :
    ltS61_boxOk 6 ⟨464, 465, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_31 :
    ltS61_boxOk 6 ⟨465, 466, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_32 :
    ltS61_boxOk 6 ⟨466, 467, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_33 :
    ltS61_boxOk 6 ⟨467, 468, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_34 :
    ltS61_boxOk 6 ⟨468, 469, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_35 :
    ltS61_boxOk 6 ⟨469, 471, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_36 :
    ltS61_boxOk 6 ⟨471, 473, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_37 :
    ltS61_boxOk 6 ⟨473, 475, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_38 :
    ltS61_boxOk 6 ⟨475, 477, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_39 :
    ltS61_boxOk 6 ⟨477, 479, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_40 :
    ltS61_boxOk 6 ⟨479, 481, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_41 :
    ltS61_boxOk 6 ⟨481, 483, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_42 :
    ltS61_boxOk 6 ⟨483, 485, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_43 :
    ltS61_boxOk 6 ⟨485, 487, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_44 :
    ltS61_boxOk 6 ⟨487, 489, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_45 :
    ltS61_boxOk 6 ⟨489, 491, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_46 :
    ltS61_boxOk 6 ⟨491, 493, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_47 :
    ltS61_boxOk 6 ⟨493, 495, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_48 :
    ltS61_boxOk 6 ⟨495, 497, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_49 :
    ltS61_boxOk 6 ⟨497, 499, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_50 :
    ltS61_boxOk 6 ⟨499, 501, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_51 :
    ltS61_boxOk 6 ⟨501, 503, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_52 :
    ltS61_boxOk 6 ⟨503, 505, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_53 :
    ltS61_boxOk 6 ⟨505, 507, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_54 :
    ltS61_boxOk 6 ⟨507, 509, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_55 :
    ltS61_boxOk 6 ⟨509, 511, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_56 :
    ltS61_boxOk 6 ⟨511, 513, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_57 :
    ltS61_boxOk 6 ⟨513, 515, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_58 :
    ltS61_boxOk 6 ⟨515, 517, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_59 :
    ltS61_boxOk 6 ⟨517, 519, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_60 :
    ltS61_boxOk 6 ⟨519, 521, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_61 :
    ltS61_boxOk 6 ⟨521, 523, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_62 :
    ltS61_boxOk 6 ⟨523, 525, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_63 :
    ltS61_boxOk 6 ⟨525, 527, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_64 :
    ltS61_boxOk 6 ⟨527, 529, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_65 :
    ltS61_boxOk 6 ⟨529, 531, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_66 :
    ltS61_boxOk 6 ⟨531, 533, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_67 :
    ltS61_boxOk 6 ⟨533, 535, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_68 :
    ltS61_boxOk 6 ⟨535, 537, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_69 :
    ltS61_boxOk 6 ⟨537, 539, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_70 :
    ltS61_boxOk 6 ⟨539, 541, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_71 :
    ltS61_boxOk 6 ⟨541, 543, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_72 :
    ltS61_boxOk 6 ⟨543, 545, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_73 :
    ltS61_boxOk 6 ⟨545, 547, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_74 :
    ltS61_boxOk 6 ⟨547, 549, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_75 :
    ltS61_boxOk 6 ⟨549, 551, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_76 :
    ltS61_boxOk 6 ⟨551, 553, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_77 :
    ltS61_boxOk 6 ⟨553, 555, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_78 :
    ltS61_boxOk 6 ⟨555, 557, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_79 :
    ltS61_boxOk 6 ⟨557, 559, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_80 :
    ltS61_boxOk 6 ⟨559, 561, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_81 :
    ltS61_boxOk 6 ⟨561, 563, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_82 :
    ltS61_boxOk 6 ⟨563, 565, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_83 :
    ltS61_boxOk 6 ⟨565, 567, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_84 :
    ltS61_boxOk 6 ⟨567, 569, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_85 :
    ltS61_boxOk 6 ⟨569, 571, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_86 :
    ltS61_boxOk 6 ⟨571, 573, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_87 :
    ltS61_boxOk 6 ⟨573, 575, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_88 :
    ltS61_boxOk 6 ⟨575, 577, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_89 :
    ltS61_boxOk 6 ⟨577, 579, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_90 :
    ltS61_boxOk 6 ⟨579, 581, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_91 :
    ltS61_boxOk 6 ⟨581, 583, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_92 :
    ltS61_boxOk 6 ⟨583, 585, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_93 :
    ltS61_boxOk 6 ⟨585, 587, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_94 :
    ltS61_boxOk 6 ⟨587, 589, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_95 :
    ltS61_boxOk 6 ⟨589, 591, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_96 :
    ltS61_boxOk 6 ⟨591, 593, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_97 :
    ltS61_boxOk 6 ⟨593, 595, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_98 :
    ltS61_boxOk 6 ⟨595, 597, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_99 :
    ltS61_boxOk 6 ⟨597, 599, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_100 :
    ltS61_boxOk 6 ⟨599, 601, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_101 :
    ltS61_boxOk 6 ⟨601, 603, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_102 :
    ltS61_boxOk 6 ⟨603, 604, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_103 :
    ltS61_boxOk 6 ⟨604, 605, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_104 :
    ltS61_boxOk 6 ⟨605, 606, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_105 :
    ltS61_boxOk 6 ⟨606, 607, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_106 :
    ltS61_boxOk 6 ⟨607, 608, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_107 :
    ltS61_boxOk 6 ⟨608, 609, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_108 :
    ltS61_boxOk 6 ⟨609, 610, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_109 :
    ltS61_boxOk 6 ⟨610, 611, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_110 :
    ltS61_boxOk 6 ⟨611, 612, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_111 :
    ltS61_boxOk 6 ⟨612, 613, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_112 :
    ltS61_boxOk 6 ⟨613, 614, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_113 :
    ltS61_boxOk 6 ⟨614, 615, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_114 :
    ltS61_boxOk 6 ⟨615, 616, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_115 :
    ltS61_boxOk 6 ⟨616, 617, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_116 :
    ltS61_boxOk 6 ⟨617, 618, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_117 :
    ltS61_boxOk 6 ⟨618, 619, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_118 :
    ltS61_boxOk 6 ⟨619, 620, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_119 :
    ltS61_boxOk 6 ⟨620, 621, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_120 :
    ltS61_boxOk 6 ⟨621, 622, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_121 :
    ltS61_boxOk 6 ⟨622, 623, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_122 :
    ltS61_boxOk 6 ⟨623, 624, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_123 :
    ltS61_boxOk 6 ⟨624, 625, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_124 :
    ltS61_boxOk 6 ⟨625, 626, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_125 :
    ltS61_boxOk 6 ⟨626, 627, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_126 :
    ltS61_boxOk 6 ⟨627, 628, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_127 :
    ltS61_boxOk 6 ⟨628, 629, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_128 :
    ltS61_boxOk 6 ⟨629, 630, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_129 :
    ltS61_boxOk 6 ⟨630, 631, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_130 :
    ltS61_boxOk 6 ⟨631, 632, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_131 :
    ltS61_boxOk 6 ⟨632, 633, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_132 :
    ltS61_boxOk 6 ⟨633, 634, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_133 :
    ltS61_boxOk 6 ⟨634, 635, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_134 :
    ltS61_boxOk 6 ⟨635, 636, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_135 :
    ltS61_boxOk 6 ⟨636, 637, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_136 :
    ltS61_boxOk 6 ⟨637, 638, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_137 :
    ltS61_boxOk 6 ⟨638, 639, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_138 :
    ltS61_boxOk 6 ⟨639, 640, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_139 :
    ltS61_boxOk 6 ⟨640, 641, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_140 :
    ltS61_boxOk 6 ⟨641, 642, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_141 :
    ltS61_boxOk 6 ⟨321, 322, 32, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_142 :
    ltS61_boxOk 6 ⟨322, 323, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_143 :
    ltS61_boxOk 6 ⟨323, 324, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_144 :
    ltS61_boxOk 6 ⟨324, 325, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_145 :
    ltS61_boxOk 6 ⟨325, 326, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_146 :
    ltS61_boxOk 6 ⟨326, 327, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_147 :
    ltS61_boxOk 6 ⟨327, 328, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_148 :
    ltS61_boxOk 6 ⟨328, 329, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_149 :
    ltS61_boxOk 6 ⟨329, 330, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_150 :
    ltS61_boxOk 6 ⟨330, 331, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_151 :
    ltS61_boxOk 6 ⟨331, 332, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_152 :
    ltS61_boxOk 6 ⟨332, 333, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_153 :
    ltS61_boxOk 6 ⟨333, 334, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_154 :
    ltS61_boxOk 6 ⟨334, 335, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_155 :
    ltS61_boxOk 6 ⟨335, 336, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_156 :
    ltS61_boxOk 6 ⟨336, 337, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_157 :
    ltS61_boxOk 6 ⟨337, 339, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_158 :
    ltS61_boxOk 6 ⟨339, 341, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_159 :
    ltS61_boxOk 6 ⟨341, 343, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_160 :
    ltS61_boxOk 6 ⟨343, 345, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_161 :
    ltS61_boxOk 6 ⟨345, 347, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_162 :
    ltS61_boxOk 6 ⟨347, 349, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_163 :
    ltS61_boxOk 6 ⟨349, 351, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_164 :
    ltS61_boxOk 6 ⟨351, 353, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_165 :
    ltS61_boxOk 6 ⟨353, 355, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_166 :
    ltS61_boxOk 6 ⟨355, 357, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_167 :
    ltS61_boxOk 6 ⟨357, 359, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_168 :
    ltS61_boxOk 6 ⟨359, 361, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_169 :
    ltS61_boxOk 6 ⟨361, 363, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_170 :
    ltS61_boxOk 6 ⟨363, 365, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_171 :
    ltS61_boxOk 6 ⟨365, 367, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_172 :
    ltS61_boxOk 6 ⟨367, 369, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_173 :
    ltS61_boxOk 6 ⟨369, 371, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_174 :
    ltS61_boxOk 6 ⟨371, 375, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_175 :
    ltS61_boxOk 6 ⟨375, 379, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_176 :
    ltS61_boxOk 6 ⟨379, 383, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_177 :
    ltS61_boxOk 6 ⟨383, 387, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_178 :
    ltS61_boxOk 6 ⟨387, 391, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_179 :
    ltS61_boxOk 6 ⟨391, 395, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_180 :
    ltS61_boxOk 6 ⟨395, 399, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_181 :
    ltS61_boxOk 6 ⟨399, 403, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_182 :
    ltS61_boxOk 6 ⟨403, 407, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_183 :
    ltS61_boxOk 6 ⟨407, 411, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_184 :
    ltS61_boxOk 6 ⟨411, 415, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_185 :
    ltS61_boxOk 6 ⟨415, 419, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_186 :
    ltS61_boxOk 6 ⟨419, 423, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_187 :
    ltS61_boxOk 6 ⟨423, 427, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_188 :
    ltS61_boxOk 6 ⟨427, 431, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_189 :
    ltS61_boxOk 6 ⟨431, 435, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_190 :
    ltS61_boxOk 6 ⟨435, 439, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_191 :
    ltS61_boxOk 6 ⟨439, 447, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_192 :
    ltS61_boxOk 6 ⟨447, 455, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_193 :
    ltS61_boxOk 6 ⟨455, 463, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_194 :
    ltS61_boxOk 6 ⟨463, 471, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_195 :
    ltS61_boxOk 6 ⟨471, 479, 32, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_196 :
    ltS61_boxOk 6 ⟨479, 487, 32, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_197 :
    ltS61_boxOk 6 ⟨487, 495, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_198 :
    ltS61_boxOk 6 ⟨495, 503, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_199 :
    ltS61_boxOk 6 ⟨503, 511, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_200 :
    ltS61_boxOk 6 ⟨511, 519, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_201 :
    ltS61_boxOk 6 ⟨519, 527, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_202 :
    ltS61_boxOk 6 ⟨527, 535, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_203 :
    ltS61_boxOk 6 ⟨535, 543, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_204 :
    ltS61_boxOk 6 ⟨543, 551, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_205 :
    ltS61_boxOk 6 ⟨551, 559, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_206 :
    ltS61_boxOk 6 ⟨559, 567, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_207 :
    ltS61_boxOk 6 ⟨567, 583, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_208 :
    ltS61_boxOk 6 ⟨583, 599, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_209 :
    ltS61_boxOk 6 ⟨599, 615, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_210 :
    ltS61_boxOk 6 ⟨615, 631, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_211 :
    ltS61_boxOk 6 ⟨631, 647, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_212 :
    ltS61_boxOk 6 ⟨647, 663, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_213 :
    ltS61_boxOk 6 ⟨663, 679, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_214 :
    ltS61_boxOk 6 ⟨679, 695, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_215 :
    ltS61_boxOk 6 ⟨695, 711, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_216 :
    ltS61_boxOk 6 ⟨711, 727, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_217 :
    ltS61_boxOk 6 ⟨727, 743, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_218 :
    ltS61_boxOk 6 ⟨743, 759, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_219 :
    ltS61_boxOk 6 ⟨759, 775, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_220 :
    ltS61_boxOk 6 ⟨775, 791, 32, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_221 :
    ltS61_boxOk 6 ⟨791, 807, 32, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_222 :
    ltS61_boxOk 6 ⟨807, 839, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_223 :
    ltS61_boxOk 6 ⟨839, 871, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_224 :
    ltS61_boxOk 6 ⟨871, 903, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_225 :
    ltS61_boxOk 6 ⟨903, 935, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_226 :
    ltS61_boxOk 6 ⟨935, 967, 32, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_227 :
    ltS61_boxOk 6 ⟨967, 999, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_228 :
    ltS61_boxOk 6 ⟨999, 1031, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_229 :
    ltS61_boxOk 6 ⟨1031, 1063, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_230 :
    ltS61_boxOk 6 ⟨1063, 1095, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_231 :
    ltS61_boxOk 6 ⟨1095, 1127, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_232 :
    ltS61_boxOk 6 ⟨1127, 1159, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_233 :
    ltS61_boxOk 6 ⟨1159, 1191, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_234 :
    ltS61_boxOk 6 ⟨1191, 1223, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_235 :
    ltS61_boxOk 6 ⟨1223, 1255, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_236 :
    ltS61_boxOk 6 ⟨1255, 1319, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_237 :
    ltS61_boxOk 6 ⟨1319, 1383, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_238 :
    ltS61_boxOk 6 ⟨1383, 1447, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_239 :
    ltS61_boxOk 6 ⟨1447, 1511, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_240 :
    ltS61_boxOk 6 ⟨1511, 1575, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_241 :
    ltS61_boxOk 6 ⟨1575, 1639, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_242 :
    ltS61_boxOk 6 ⟨1639, 1703, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_243 :
    ltS61_boxOk 6 ⟨1703, 1767, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_244 :
    ltS61_boxOk 6 ⟨1767, 1831, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_245 :
    ltS61_boxOk 6 ⟨1831, 1920, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS61_sp6_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      6 60 1
      519 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      6 60 1
      7 1 (ltS61_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_59 <|
  hr
private theorem ltS61_sp6_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      6 60 1
      621 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      6 60 1
      519 64 (ltS61_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_119 <|
  hr
private theorem ltS61_sp6_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      6 60 1
      395 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      6 60 1
      621 64 (ltS61_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_179 <|
  hr
private theorem ltS61_sp6_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      6 60 1
      1511 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      6 60 1
      395 32 (ltS61_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_239 <|
  hr
private theorem ltS61_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      6 60 1
      1511 32 ltS61_sp6_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS61_sp6_245 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS61_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS61_m11 ltS61_m11Col ltS61_hsI
      6 60 1
      7 1 ltS61_sp6_boxes = true :=
  ltS61_sp6_ok_s0 <|
  ltS61_sp6_ok_s1 <|
  ltS61_sp6_ok_s2 <|
  ltS61_sp6_ok_s3 <|
  ltS61_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
