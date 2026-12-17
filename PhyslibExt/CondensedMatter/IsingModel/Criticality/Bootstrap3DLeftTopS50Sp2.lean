/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Core

/-!
# Single Spin Chunk 2 for `[0.5120, 0.5125] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS50` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS50_sp6_0 :
    ltS50_boxOk 6 ⟨896, 897, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_1 :
    ltS50_boxOk 6 ⟨897, 898, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_2 :
    ltS50_boxOk 6 ⟨898, 899, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_3 :
    ltS50_boxOk 6 ⟨899, 900, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_4 :
    ltS50_boxOk 6 ⟨900, 901, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_5 :
    ltS50_boxOk 6 ⟨901, 902, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_6 :
    ltS50_boxOk 6 ⟨902, 903, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_7 :
    ltS50_boxOk 6 ⟨903, 904, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_8 :
    ltS50_boxOk 6 ⟨904, 905, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_9 :
    ltS50_boxOk 6 ⟨905, 906, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_10 :
    ltS50_boxOk 6 ⟨906, 907, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_11 :
    ltS50_boxOk 6 ⟨907, 908, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_12 :
    ltS50_boxOk 6 ⟨908, 909, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_13 :
    ltS50_boxOk 6 ⟨909, 910, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_14 :
    ltS50_boxOk 6 ⟨910, 911, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_15 :
    ltS50_boxOk 6 ⟨911, 912, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_16 :
    ltS50_boxOk 6 ⟨456, 457, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_17 :
    ltS50_boxOk 6 ⟨457, 458, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_18 :
    ltS50_boxOk 6 ⟨458, 459, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_19 :
    ltS50_boxOk 6 ⟨459, 460, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_20 :
    ltS50_boxOk 6 ⟨460, 461, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_21 :
    ltS50_boxOk 6 ⟨461, 462, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_22 :
    ltS50_boxOk 6 ⟨462, 463, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_23 :
    ltS50_boxOk 6 ⟨463, 464, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_24 :
    ltS50_boxOk 6 ⟨464, 465, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_25 :
    ltS50_boxOk 6 ⟨465, 466, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_26 :
    ltS50_boxOk 6 ⟨466, 467, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_27 :
    ltS50_boxOk 6 ⟨467, 468, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_28 :
    ltS50_boxOk 6 ⟨468, 469, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_29 :
    ltS50_boxOk 6 ⟨469, 471, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_30 :
    ltS50_boxOk 6 ⟨471, 473, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_31 :
    ltS50_boxOk 6 ⟨473, 475, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_32 :
    ltS50_boxOk 6 ⟨475, 477, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_33 :
    ltS50_boxOk 6 ⟨477, 479, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_34 :
    ltS50_boxOk 6 ⟨479, 481, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_35 :
    ltS50_boxOk 6 ⟨481, 483, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_36 :
    ltS50_boxOk 6 ⟨483, 485, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_37 :
    ltS50_boxOk 6 ⟨485, 487, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_38 :
    ltS50_boxOk 6 ⟨487, 489, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_39 :
    ltS50_boxOk 6 ⟨489, 491, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_40 :
    ltS50_boxOk 6 ⟨491, 493, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_41 :
    ltS50_boxOk 6 ⟨493, 495, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_42 :
    ltS50_boxOk 6 ⟨495, 497, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_43 :
    ltS50_boxOk 6 ⟨497, 499, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_44 :
    ltS50_boxOk 6 ⟨499, 501, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_45 :
    ltS50_boxOk 6 ⟨501, 503, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_46 :
    ltS50_boxOk 6 ⟨503, 505, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_47 :
    ltS50_boxOk 6 ⟨505, 507, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_48 :
    ltS50_boxOk 6 ⟨507, 509, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_49 :
    ltS50_boxOk 6 ⟨509, 511, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_50 :
    ltS50_boxOk 6 ⟨511, 513, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_51 :
    ltS50_boxOk 6 ⟨513, 515, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_52 :
    ltS50_boxOk 6 ⟨515, 517, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_53 :
    ltS50_boxOk 6 ⟨517, 519, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_54 :
    ltS50_boxOk 6 ⟨519, 521, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_55 :
    ltS50_boxOk 6 ⟨521, 523, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_56 :
    ltS50_boxOk 6 ⟨523, 525, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_57 :
    ltS50_boxOk 6 ⟨525, 527, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_58 :
    ltS50_boxOk 6 ⟨527, 529, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_59 :
    ltS50_boxOk 6 ⟨529, 531, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_60 :
    ltS50_boxOk 6 ⟨531, 533, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_61 :
    ltS50_boxOk 6 ⟨533, 535, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_62 :
    ltS50_boxOk 6 ⟨535, 537, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_63 :
    ltS50_boxOk 6 ⟨537, 539, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_64 :
    ltS50_boxOk 6 ⟨539, 541, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_65 :
    ltS50_boxOk 6 ⟨541, 543, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_66 :
    ltS50_boxOk 6 ⟨543, 545, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_67 :
    ltS50_boxOk 6 ⟨545, 547, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_68 :
    ltS50_boxOk 6 ⟨547, 549, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_69 :
    ltS50_boxOk 6 ⟨549, 551, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_70 :
    ltS50_boxOk 6 ⟨551, 553, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_71 :
    ltS50_boxOk 6 ⟨553, 555, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_72 :
    ltS50_boxOk 6 ⟨555, 557, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_73 :
    ltS50_boxOk 6 ⟨557, 559, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_74 :
    ltS50_boxOk 6 ⟨559, 561, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_75 :
    ltS50_boxOk 6 ⟨561, 563, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_76 :
    ltS50_boxOk 6 ⟨563, 565, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_77 :
    ltS50_boxOk 6 ⟨565, 567, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_78 :
    ltS50_boxOk 6 ⟨567, 569, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_79 :
    ltS50_boxOk 6 ⟨569, 571, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_80 :
    ltS50_boxOk 6 ⟨571, 573, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_81 :
    ltS50_boxOk 6 ⟨573, 575, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_82 :
    ltS50_boxOk 6 ⟨575, 577, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_83 :
    ltS50_boxOk 6 ⟨577, 579, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_84 :
    ltS50_boxOk 6 ⟨579, 581, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_85 :
    ltS50_boxOk 6 ⟨581, 583, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_86 :
    ltS50_boxOk 6 ⟨583, 585, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_87 :
    ltS50_boxOk 6 ⟨585, 587, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_88 :
    ltS50_boxOk 6 ⟨587, 589, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_89 :
    ltS50_boxOk 6 ⟨589, 591, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_90 :
    ltS50_boxOk 6 ⟨591, 593, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_91 :
    ltS50_boxOk 6 ⟨593, 595, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_92 :
    ltS50_boxOk 6 ⟨595, 597, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_93 :
    ltS50_boxOk 6 ⟨597, 599, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_94 :
    ltS50_boxOk 6 ⟨599, 601, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_95 :
    ltS50_boxOk 6 ⟨601, 603, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_96 :
    ltS50_boxOk 6 ⟨603, 605, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_97 :
    ltS50_boxOk 6 ⟨605, 607, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_98 :
    ltS50_boxOk 6 ⟨607, 609, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_99 :
    ltS50_boxOk 6 ⟨609, 610, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_100 :
    ltS50_boxOk 6 ⟨610, 611, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_101 :
    ltS50_boxOk 6 ⟨611, 612, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_102 :
    ltS50_boxOk 6 ⟨612, 613, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_103 :
    ltS50_boxOk 6 ⟨613, 614, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_104 :
    ltS50_boxOk 6 ⟨614, 615, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_105 :
    ltS50_boxOk 6 ⟨615, 616, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_106 :
    ltS50_boxOk 6 ⟨616, 617, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_107 :
    ltS50_boxOk 6 ⟨617, 618, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_108 :
    ltS50_boxOk 6 ⟨618, 619, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_109 :
    ltS50_boxOk 6 ⟨619, 620, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_110 :
    ltS50_boxOk 6 ⟨620, 621, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_111 :
    ltS50_boxOk 6 ⟨621, 622, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_112 :
    ltS50_boxOk 6 ⟨622, 623, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_113 :
    ltS50_boxOk 6 ⟨623, 624, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_114 :
    ltS50_boxOk 6 ⟨624, 625, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_115 :
    ltS50_boxOk 6 ⟨625, 626, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_116 :
    ltS50_boxOk 6 ⟨626, 627, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_117 :
    ltS50_boxOk 6 ⟨627, 628, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_118 :
    ltS50_boxOk 6 ⟨628, 629, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_119 :
    ltS50_boxOk 6 ⟨629, 630, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_120 :
    ltS50_boxOk 6 ⟨630, 631, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_121 :
    ltS50_boxOk 6 ⟨631, 632, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_122 :
    ltS50_boxOk 6 ⟨632, 633, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_123 :
    ltS50_boxOk 6 ⟨633, 634, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_124 :
    ltS50_boxOk 6 ⟨317, 318, 32, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_125 :
    ltS50_boxOk 6 ⟨318, 319, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_126 :
    ltS50_boxOk 6 ⟨319, 320, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_127 :
    ltS50_boxOk 6 ⟨320, 321, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_128 :
    ltS50_boxOk 6 ⟨321, 322, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_129 :
    ltS50_boxOk 6 ⟨322, 323, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_130 :
    ltS50_boxOk 6 ⟨323, 324, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_131 :
    ltS50_boxOk 6 ⟨324, 325, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_132 :
    ltS50_boxOk 6 ⟨325, 326, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_133 :
    ltS50_boxOk 6 ⟨326, 327, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_134 :
    ltS50_boxOk 6 ⟨327, 328, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_135 :
    ltS50_boxOk 6 ⟨328, 329, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_136 :
    ltS50_boxOk 6 ⟨329, 330, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_137 :
    ltS50_boxOk 6 ⟨330, 331, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_138 :
    ltS50_boxOk 6 ⟨331, 332, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_139 :
    ltS50_boxOk 6 ⟨166, 167, 16, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_140 :
    ltS50_boxOk 6 ⟨167, 168, 16, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_141 :
    ltS50_boxOk 6 ⟨168, 169, 16, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_142 :
    ltS50_boxOk 6 ⟨169, 170, 16, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_143 :
    ltS50_boxOk 6 ⟨170, 171, 16, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_144 :
    ltS50_boxOk 6 ⟨171, 172, 16, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_145 :
    ltS50_boxOk 6 ⟨172, 173, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_146 :
    ltS50_boxOk 6 ⟨173, 174, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_147 :
    ltS50_boxOk 6 ⟨174, 175, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_148 :
    ltS50_boxOk 6 ⟨175, 176, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_149 :
    ltS50_boxOk 6 ⟨176, 177, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_150 :
    ltS50_boxOk 6 ⟨177, 178, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_151 :
    ltS50_boxOk 6 ⟨178, 179, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_152 :
    ltS50_boxOk 6 ⟨179, 180, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_153 :
    ltS50_boxOk 6 ⟨180, 181, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_154 :
    ltS50_boxOk 6 ⟨181, 183, 16, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_155 :
    ltS50_boxOk 6 ⟨183, 185, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_156 :
    ltS50_boxOk 6 ⟨185, 187, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_157 :
    ltS50_boxOk 6 ⟨187, 189, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_158 :
    ltS50_boxOk 6 ⟨189, 191, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_159 :
    ltS50_boxOk 6 ⟨191, 193, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_160 :
    ltS50_boxOk 6 ⟨193, 195, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_161 :
    ltS50_boxOk 6 ⟨195, 197, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_162 :
    ltS50_boxOk 6 ⟨197, 199, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_163 :
    ltS50_boxOk 6 ⟨199, 201, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_164 :
    ltS50_boxOk 6 ⟨201, 203, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_165 :
    ltS50_boxOk 6 ⟨203, 205, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_166 :
    ltS50_boxOk 6 ⟨205, 207, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_167 :
    ltS50_boxOk 6 ⟨207, 209, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_168 :
    ltS50_boxOk 6 ⟨209, 213, 16, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_169 :
    ltS50_boxOk 6 ⟨213, 217, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_170 :
    ltS50_boxOk 6 ⟨217, 221, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_171 :
    ltS50_boxOk 6 ⟨221, 225, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_172 :
    ltS50_boxOk 6 ⟨225, 229, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_173 :
    ltS50_boxOk 6 ⟨229, 233, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_174 :
    ltS50_boxOk 6 ⟨233, 237, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_175 :
    ltS50_boxOk 6 ⟨237, 241, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_176 :
    ltS50_boxOk 6 ⟨241, 245, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_177 :
    ltS50_boxOk 6 ⟨245, 249, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_178 :
    ltS50_boxOk 6 ⟨249, 253, 16, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_179 :
    ltS50_boxOk 6 ⟨253, 257, 16, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_180 :
    ltS50_boxOk 6 ⟨257, 261, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_181 :
    ltS50_boxOk 6 ⟨261, 269, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_182 :
    ltS50_boxOk 6 ⟨269, 277, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_183 :
    ltS50_boxOk 6 ⟨277, 285, 16, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_184 :
    ltS50_boxOk 6 ⟨285, 293, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_185 :
    ltS50_boxOk 6 ⟨293, 301, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_186 :
    ltS50_boxOk 6 ⟨301, 309, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_187 :
    ltS50_boxOk 6 ⟨309, 317, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_188 :
    ltS50_boxOk 6 ⟨317, 325, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_189 :
    ltS50_boxOk 6 ⟨325, 333, 16, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_190 :
    ltS50_boxOk 6 ⟨333, 341, 16, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_191 :
    ltS50_boxOk 6 ⟨341, 349, 16, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_192 :
    ltS50_boxOk 6 ⟨349, 357, 16, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_193 :
    ltS50_boxOk 6 ⟨357, 373, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_194 :
    ltS50_boxOk 6 ⟨373, 389, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_195 :
    ltS50_boxOk 6 ⟨389, 405, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_196 :
    ltS50_boxOk 6 ⟨405, 421, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_197 :
    ltS50_boxOk 6 ⟨421, 437, 16, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_198 :
    ltS50_boxOk 6 ⟨437, 453, 16, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_199 :
    ltS50_boxOk 6 ⟨453, 469, 16, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_200 :
    ltS50_boxOk 6 ⟨469, 485, 16, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_201 :
    ltS50_boxOk 6 ⟨485, 501, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_202 :
    ltS50_boxOk 6 ⟨501, 517, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_203 :
    ltS50_boxOk 6 ⟨517, 533, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_204 :
    ltS50_boxOk 6 ⟨533, 565, 16, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_205 :
    ltS50_boxOk 6 ⟨565, 597, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_206 :
    ltS50_boxOk 6 ⟨597, 629, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_207 :
    ltS50_boxOk 6 ⟨629, 661, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_208 :
    ltS50_boxOk 6 ⟨661, 693, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_209 :
    ltS50_boxOk 6 ⟨693, 725, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_210 :
    ltS50_boxOk 6 ⟨725, 757, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_211 :
    ltS50_boxOk 6 ⟨757, 789, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_212 :
    ltS50_boxOk 6 ⟨789, 821, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_213 :
    ltS50_boxOk 6 ⟨821, 853, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_214 :
    ltS50_boxOk 6 ⟨853, 885, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_215 :
    ltS50_boxOk 6 ⟨885, 949, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_216 :
    ltS50_boxOk 6 ⟨949, 960, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      6 60 1
      531 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      6 60 1
      7 1 (ltS50_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_59 <|
  hr
private theorem ltS50_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      6 60 1
      630 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      6 60 1
      531 64 (ltS50_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_119 <|
  hr
private theorem ltS50_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      6 60 1
      257 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      6 60 1
      630 64 (ltS50_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_179 <|
  hr
private theorem ltS50_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      6 60 1
      257 16 ltS50_sp6_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp6_216 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS50_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      6 60 1
      7 1 ltS50_sp6_boxes = true :=
  ltS50_sp6_ok_s0 <|
  ltS50_sp6_ok_s1 <|
  ltS50_sp6_ok_s2 <|
  ltS50_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
