/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Even Chunk 1 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_ev2_0 :
    sms3_00_evBoxOk 2 ⟨384, 385, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_1 :
    sms3_00_evBoxOk 2 ⟨385, 387, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_2 :
    sms3_00_evBoxOk 2 ⟨387, 389, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_3 :
    sms3_00_evBoxOk 2 ⟨389, 391, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_4 :
    sms3_00_evBoxOk 2 ⟨391, 393, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_5 :
    sms3_00_evBoxOk 2 ⟨393, 397, 128, 23, 9, 2⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_6 :
    sms3_00_evBoxOk 2 ⟨397, 401, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_7 :
    sms3_00_evBoxOk 2 ⟨401, 405, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_8 :
    sms3_00_evBoxOk 2 ⟨405, 409, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_9 :
    sms3_00_evBoxOk 2 ⟨409, 413, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_10 :
    sms3_00_evBoxOk 2 ⟨413, 417, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_11 :
    sms3_00_evBoxOk 2 ⟨417, 421, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_12 :
    sms3_00_evBoxOk 2 ⟨421, 425, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_13 :
    sms3_00_evBoxOk 2 ⟨425, 429, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_14 :
    sms3_00_evBoxOk 2 ⟨429, 433, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_15 :
    sms3_00_evBoxOk 2 ⟨433, 437, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_16 :
    sms3_00_evBoxOk 2 ⟨437, 441, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_17 :
    sms3_00_evBoxOk 2 ⟨441, 445, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_18 :
    sms3_00_evBoxOk 2 ⟨445, 449, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_19 :
    sms3_00_evBoxOk 2 ⟨449, 453, 128, 23, 9, 2⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_20 :
    sms3_00_evBoxOk 2 ⟨453, 455, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_21 :
    sms3_00_evBoxOk 2 ⟨455, 457, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_22 :
    sms3_00_evBoxOk 2 ⟨457, 459, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_23 :
    sms3_00_evBoxOk 2 ⟨459, 461, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_24 :
    sms3_00_evBoxOk 2 ⟨461, 463, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_25 :
    sms3_00_evBoxOk 2 ⟨463, 465, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_26 :
    sms3_00_evBoxOk 2 ⟨465, 467, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_27 :
    sms3_00_evBoxOk 2 ⟨467, 469, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_28 :
    sms3_00_evBoxOk 2 ⟨469, 471, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_29 :
    sms3_00_evBoxOk 2 ⟨471, 473, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_30 :
    sms3_00_evBoxOk 2 ⟨473, 475, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_31 :
    sms3_00_evBoxOk 2 ⟨475, 477, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_32 :
    sms3_00_evBoxOk 2 ⟨477, 479, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_33 :
    sms3_00_evBoxOk 2 ⟨479, 481, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_34 :
    sms3_00_evBoxOk 2 ⟨481, 483, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_35 :
    sms3_00_evBoxOk 2 ⟨483, 485, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_36 :
    sms3_00_evBoxOk 2 ⟨485, 487, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_37 :
    sms3_00_evBoxOk 2 ⟨487, 489, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_38 :
    sms3_00_evBoxOk 2 ⟨489, 491, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_39 :
    sms3_00_evBoxOk 2 ⟨491, 493, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_40 :
    sms3_00_evBoxOk 2 ⟨493, 495, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_41 :
    sms3_00_evBoxOk 2 ⟨495, 497, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_42 :
    sms3_00_evBoxOk 2 ⟨497, 499, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_43 :
    sms3_00_evBoxOk 2 ⟨499, 501, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_44 :
    sms3_00_evBoxOk 2 ⟨501, 503, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_45 :
    sms3_00_evBoxOk 2 ⟨503, 505, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_46 :
    sms3_00_evBoxOk 2 ⟨505, 507, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_47 :
    sms3_00_evBoxOk 2 ⟨507, 509, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_48 :
    sms3_00_evBoxOk 2 ⟨509, 511, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_49 :
    sms3_00_evBoxOk 2 ⟨511, 513, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_50 :
    sms3_00_evBoxOk 2 ⟨513, 515, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_51 :
    sms3_00_evBoxOk 2 ⟨515, 517, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_52 :
    sms3_00_evBoxOk 2 ⟨517, 519, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_53 :
    sms3_00_evBoxOk 2 ⟨519, 521, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_54 :
    sms3_00_evBoxOk 2 ⟨521, 523, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_55 :
    sms3_00_evBoxOk 2 ⟨523, 525, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_56 :
    sms3_00_evBoxOk 2 ⟨525, 527, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_57 :
    sms3_00_evBoxOk 2 ⟨527, 529, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_58 :
    sms3_00_evBoxOk 2 ⟨529, 531, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_59 :
    sms3_00_evBoxOk 2 ⟨531, 533, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_60 :
    sms3_00_evBoxOk 2 ⟨533, 535, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_61 :
    sms3_00_evBoxOk 2 ⟨535, 537, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_62 :
    sms3_00_evBoxOk 2 ⟨537, 539, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_63 :
    sms3_00_evBoxOk 2 ⟨539, 541, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_64 :
    sms3_00_evBoxOk 2 ⟨541, 543, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_65 :
    sms3_00_evBoxOk 2 ⟨543, 545, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_66 :
    sms3_00_evBoxOk 2 ⟨545, 547, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_67 :
    sms3_00_evBoxOk 2 ⟨547, 549, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_68 :
    sms3_00_evBoxOk 2 ⟨549, 551, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_69 :
    sms3_00_evBoxOk 2 ⟨551, 553, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_70 :
    sms3_00_evBoxOk 2 ⟨553, 555, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_71 :
    sms3_00_evBoxOk 2 ⟨555, 557, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_72 :
    sms3_00_evBoxOk 2 ⟨557, 559, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_73 :
    sms3_00_evBoxOk 2 ⟨559, 561, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_74 :
    sms3_00_evBoxOk 2 ⟨561, 563, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_75 :
    sms3_00_evBoxOk 2 ⟨563, 565, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_76 :
    sms3_00_evBoxOk 2 ⟨565, 567, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_77 :
    sms3_00_evBoxOk 2 ⟨567, 569, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_78 :
    sms3_00_evBoxOk 2 ⟨569, 573, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_79 :
    sms3_00_evBoxOk 2 ⟨573, 577, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_80 :
    sms3_00_evBoxOk 2 ⟨577, 581, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_81 :
    sms3_00_evBoxOk 2 ⟨581, 585, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_82 :
    sms3_00_evBoxOk 2 ⟨585, 589, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_83 :
    sms3_00_evBoxOk 2 ⟨589, 593, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_84 :
    sms3_00_evBoxOk 2 ⟨593, 597, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_85 :
    sms3_00_evBoxOk 2 ⟨597, 601, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_86 :
    sms3_00_evBoxOk 2 ⟨601, 605, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_87 :
    sms3_00_evBoxOk 2 ⟨605, 609, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_88 :
    sms3_00_evBoxOk 2 ⟨609, 613, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_89 :
    sms3_00_evBoxOk 2 ⟨613, 617, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_90 :
    sms3_00_evBoxOk 2 ⟨617, 621, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_91 :
    sms3_00_evBoxOk 2 ⟨621, 625, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_92 :
    sms3_00_evBoxOk 2 ⟨625, 629, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_93 :
    sms3_00_evBoxOk 2 ⟨629, 633, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_94 :
    sms3_00_evBoxOk 2 ⟨633, 637, 128, 22, 8, 2⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_95 :
    sms3_00_evBoxOk 2 ⟨637, 639, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_96 :
    sms3_00_evBoxOk 2 ⟨639, 641, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_97 :
    sms3_00_evBoxOk 2 ⟨641, 643, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_98 :
    sms3_00_evBoxOk 2 ⟨643, 645, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_99 :
    sms3_00_evBoxOk 2 ⟨645, 647, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_100 :
    sms3_00_evBoxOk 2 ⟨647, 649, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_101 :
    sms3_00_evBoxOk 2 ⟨649, 651, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_102 :
    sms3_00_evBoxOk 2 ⟨651, 653, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_103 :
    sms3_00_evBoxOk 2 ⟨653, 655, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_104 :
    sms3_00_evBoxOk 2 ⟨655, 657, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_105 :
    sms3_00_evBoxOk 2 ⟨657, 659, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_106 :
    sms3_00_evBoxOk 2 ⟨659, 661, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_107 :
    sms3_00_evBoxOk 2 ⟨661, 663, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_108 :
    sms3_00_evBoxOk 2 ⟨663, 665, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_109 :
    sms3_00_evBoxOk 2 ⟨665, 667, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_110 :
    sms3_00_evBoxOk 2 ⟨667, 669, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_111 :
    sms3_00_evBoxOk 2 ⟨669, 671, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_112 :
    sms3_00_evBoxOk 2 ⟨671, 673, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_113 :
    sms3_00_evBoxOk 2 ⟨673, 675, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_114 :
    sms3_00_evBoxOk 2 ⟨675, 677, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_115 :
    sms3_00_evBoxOk 2 ⟨677, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_116 :
    sms3_00_evBoxOk 2 ⟨679, 681, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_117 :
    sms3_00_evBoxOk 2 ⟨681, 683, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_118 :
    sms3_00_evBoxOk 2 ⟨683, 685, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_119 :
    sms3_00_evBoxOk 2 ⟨685, 687, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_120 :
    sms3_00_evBoxOk 2 ⟨687, 689, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_121 :
    sms3_00_evBoxOk 2 ⟨689, 691, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_122 :
    sms3_00_evBoxOk 2 ⟨691, 693, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_123 :
    sms3_00_evBoxOk 2 ⟨693, 695, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_124 :
    sms3_00_evBoxOk 2 ⟨695, 696, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_125 :
    sms3_00_evBoxOk 2 ⟨696, 697, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_126 :
    sms3_00_evBoxOk 2 ⟨697, 698, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_127 :
    sms3_00_evBoxOk 2 ⟨698, 699, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_128 :
    sms3_00_evBoxOk 2 ⟨699, 700, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_129 :
    sms3_00_evBoxOk 2 ⟨700, 701, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_130 :
    sms3_00_evBoxOk 2 ⟨701, 702, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_131 :
    sms3_00_evBoxOk 2 ⟨702, 703, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_132 :
    sms3_00_evBoxOk 2 ⟨703, 704, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_133 :
    sms3_00_evBoxOk 2 ⟨704, 705, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_134 :
    sms3_00_evBoxOk 2 ⟨705, 706, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_135 :
    sms3_00_evBoxOk 2 ⟨706, 707, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_136 :
    sms3_00_evBoxOk 2 ⟨707, 708, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_137 :
    sms3_00_evBoxOk 2 ⟨708, 709, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_138 :
    sms3_00_evBoxOk 2 ⟨709, 710, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_139 :
    sms3_00_evBoxOk 2 ⟨710, 711, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_140 :
    sms3_00_evBoxOk 2 ⟨711, 712, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_141 :
    sms3_00_evBoxOk 2 ⟨712, 713, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_142 :
    sms3_00_evBoxOk 2 ⟨713, 714, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_143 :
    sms3_00_evBoxOk 2 ⟨714, 715, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_144 :
    sms3_00_evBoxOk 2 ⟨715, 716, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_145 :
    sms3_00_evBoxOk 2 ⟨716, 717, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_146 :
    sms3_00_evBoxOk 2 ⟨717, 718, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_147 :
    sms3_00_evBoxOk 2 ⟨718, 719, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_148 :
    sms3_00_evBoxOk 2 ⟨719, 720, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_149 :
    sms3_00_evBoxOk 2 ⟨720, 721, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_150 :
    sms3_00_evBoxOk 2 ⟨721, 722, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_151 :
    sms3_00_evBoxOk 2 ⟨722, 723, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_152 :
    sms3_00_evBoxOk 2 ⟨723, 724, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_153 :
    sms3_00_evBoxOk 2 ⟨362, 363, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_154 :
    sms3_00_evBoxOk 2 ⟨363, 364, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_155 :
    sms3_00_evBoxOk 2 ⟨364, 365, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_156 :
    sms3_00_evBoxOk 2 ⟨365, 366, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_157 :
    sms3_00_evBoxOk 2 ⟨366, 367, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_158 :
    sms3_00_evBoxOk 2 ⟨367, 368, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_159 :
    sms3_00_evBoxOk 2 ⟨368, 369, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_160 :
    sms3_00_evBoxOk 2 ⟨369, 370, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_161 :
    sms3_00_evBoxOk 2 ⟨370, 371, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_162 :
    sms3_00_evBoxOk 2 ⟨371, 372, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_163 :
    sms3_00_evBoxOk 2 ⟨372, 373, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_164 :
    sms3_00_evBoxOk 2 ⟨373, 374, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_165 :
    sms3_00_evBoxOk 2 ⟨374, 375, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_166 :
    sms3_00_evBoxOk 2 ⟨375, 376, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_167 :
    sms3_00_evBoxOk 2 ⟨376, 377, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_168 :
    sms3_00_evBoxOk 2 ⟨377, 378, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_169 :
    sms3_00_evBoxOk 2 ⟨378, 379, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_170 :
    sms3_00_evBoxOk 2 ⟨379, 380, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_171 :
    sms3_00_evBoxOk 2 ⟨380, 381, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_172 :
    sms3_00_evBoxOk 2 ⟨381, 382, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_173 :
    sms3_00_evBoxOk 2 ⟨382, 383, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_174 :
    sms3_00_evBoxOk 2 ⟨383, 385, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_175 :
    sms3_00_evBoxOk 2 ⟨385, 387, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_176 :
    sms3_00_evBoxOk 2 ⟨387, 389, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_177 :
    sms3_00_evBoxOk 2 ⟨389, 391, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_178 :
    sms3_00_evBoxOk 2 ⟨391, 393, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_179 :
    sms3_00_evBoxOk 2 ⟨393, 395, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_180 :
    sms3_00_evBoxOk 2 ⟨395, 397, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_181 :
    sms3_00_evBoxOk 2 ⟨397, 399, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_182 :
    sms3_00_evBoxOk 2 ⟨399, 401, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_183 :
    sms3_00_evBoxOk 2 ⟨401, 403, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_184 :
    sms3_00_evBoxOk 2 ⟨403, 405, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_185 :
    sms3_00_evBoxOk 2 ⟨405, 407, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_186 :
    sms3_00_evBoxOk 2 ⟨407, 409, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_187 :
    sms3_00_evBoxOk 2 ⟨409, 411, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_188 :
    sms3_00_evBoxOk 2 ⟨411, 413, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_189 :
    sms3_00_evBoxOk 2 ⟨413, 415, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_190 :
    sms3_00_evBoxOk 2 ⟨415, 417, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_191 :
    sms3_00_evBoxOk 2 ⟨417, 419, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_192 :
    sms3_00_evBoxOk 2 ⟨419, 421, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_193 :
    sms3_00_evBoxOk 2 ⟨421, 423, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_194 :
    sms3_00_evBoxOk 2 ⟨423, 425, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_195 :
    sms3_00_evBoxOk 2 ⟨425, 427, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_196 :
    sms3_00_evBoxOk 2 ⟨427, 429, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_197 :
    sms3_00_evBoxOk 2 ⟨429, 431, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_198 :
    sms3_00_evBoxOk 2 ⟨431, 433, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_199 :
    sms3_00_evBoxOk 2 ⟨433, 435, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_200 :
    sms3_00_evBoxOk 2 ⟨435, 437, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_201 :
    sms3_00_evBoxOk 2 ⟨437, 439, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_202 :
    sms3_00_evBoxOk 2 ⟨439, 441, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_203 :
    sms3_00_evBoxOk 2 ⟨441, 443, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_204 :
    sms3_00_evBoxOk 2 ⟨443, 445, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_205 :
    sms3_00_evBoxOk 2 ⟨445, 447, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_206 :
    sms3_00_evBoxOk 2 ⟨447, 449, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_207 :
    sms3_00_evBoxOk 2 ⟨449, 451, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_208 :
    sms3_00_evBoxOk 2 ⟨451, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_209 :
    sms3_00_evBoxOk 2 ⟨453, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_210 :
    sms3_00_evBoxOk 2 ⟨455, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_211 :
    sms3_00_evBoxOk 2 ⟨457, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_212 :
    sms3_00_evBoxOk 2 ⟨459, 461, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_213 :
    sms3_00_evBoxOk 2 ⟨461, 463, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_214 :
    sms3_00_evBoxOk 2 ⟨463, 465, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_215 :
    sms3_00_evBoxOk 2 ⟨465, 467, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_216 :
    sms3_00_evBoxOk 2 ⟨467, 469, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_217 :
    sms3_00_evBoxOk 2 ⟨469, 471, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_218 :
    sms3_00_evBoxOk 2 ⟨471, 473, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_219 :
    sms3_00_evBoxOk 2 ⟨473, 475, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_220 :
    sms3_00_evBoxOk 2 ⟨475, 477, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_221 :
    sms3_00_evBoxOk 2 ⟨477, 479, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_222 :
    sms3_00_evBoxOk 2 ⟨479, 481, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_223 :
    sms3_00_evBoxOk 2 ⟨481, 483, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_224 :
    sms3_00_evBoxOk 2 ⟨483, 485, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_225 :
    sms3_00_evBoxOk 2 ⟨485, 487, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_226 :
    sms3_00_evBoxOk 2 ⟨487, 489, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_227 :
    sms3_00_evBoxOk 2 ⟨489, 491, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_228 :
    sms3_00_evBoxOk 2 ⟨491, 493, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_229 :
    sms3_00_evBoxOk 2 ⟨493, 495, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_230 :
    sms3_00_evBoxOk 2 ⟨495, 497, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_231 :
    sms3_00_evBoxOk 2 ⟨497, 499, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_232 :
    sms3_00_evBoxOk 2 ⟨499, 501, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_233 :
    sms3_00_evBoxOk 2 ⟨501, 503, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_234 :
    sms3_00_evBoxOk 2 ⟨503, 505, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_235 :
    sms3_00_evBoxOk 2 ⟨505, 507, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_236 :
    sms3_00_evBoxOk 2 ⟨507, 509, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_237 :
    sms3_00_evBoxOk 2 ⟨509, 511, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_238 :
    sms3_00_evBoxOk 2 ⟨511, 513, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_239 :
    sms3_00_evBoxOk 2 ⟨513, 515, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_240 :
    sms3_00_evBoxOk 2 ⟨515, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_241 :
    sms3_00_evBoxOk 2 ⟨517, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_242 :
    sms3_00_evBoxOk 2 ⟨519, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_243 :
    sms3_00_evBoxOk 2 ⟨521, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_244 :
    sms3_00_evBoxOk 2 ⟨523, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_245 :
    sms3_00_evBoxOk 2 ⟨525, 527, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_246 :
    sms3_00_evBoxOk 2 ⟨527, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_247 :
    sms3_00_evBoxOk 2 ⟨529, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_248 :
    sms3_00_evBoxOk 2 ⟨531, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_249 :
    sms3_00_evBoxOk 2 ⟨533, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_250 :
    sms3_00_evBoxOk 2 ⟨535, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_251 :
    sms3_00_evBoxOk 2 ⟨537, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_252 :
    sms3_00_evBoxOk 2 ⟨539, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_253 :
    sms3_00_evBoxOk 2 ⟨541, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_254 :
    sms3_00_evBoxOk 2 ⟨543, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_255 :
    sms3_00_evBoxOk 2 ⟨545, 547, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_256 :
    sms3_00_evBoxOk 2 ⟨547, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_257 :
    sms3_00_evBoxOk 2 ⟨549, 551, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_258 :
    sms3_00_evBoxOk 2 ⟨551, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_259 :
    sms3_00_evBoxOk 2 ⟨553, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_260 :
    sms3_00_evBoxOk 2 ⟨555, 557, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_261 :
    sms3_00_evBoxOk 2 ⟨557, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_262 :
    sms3_00_evBoxOk 2 ⟨559, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_263 :
    sms3_00_evBoxOk 2 ⟨561, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_264 :
    sms3_00_evBoxOk 2 ⟨563, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_265 :
    sms3_00_evBoxOk 2 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_266 :
    sms3_00_evBoxOk 2 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_267 :
    sms3_00_evBoxOk 2 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_268 :
    sms3_00_evBoxOk 2 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_269 :
    sms3_00_evBoxOk 2 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_270 :
    sms3_00_evBoxOk 2 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_271 :
    sms3_00_evBoxOk 2 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_272 :
    sms3_00_evBoxOk 2 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_273 :
    sms3_00_evBoxOk 2 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_274 :
    sms3_00_evBoxOk 2 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_275 :
    sms3_00_evBoxOk 2 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_276 :
    sms3_00_evBoxOk 2 ⟨587, 589, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_277 :
    sms3_00_evBoxOk 2 ⟨589, 591, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_278 :
    sms3_00_evBoxOk 2 ⟨591, 593, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_279 :
    sms3_00_evBoxOk 2 ⟨593, 595, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_280 :
    sms3_00_evBoxOk 2 ⟨595, 597, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_281 :
    sms3_00_evBoxOk 2 ⟨597, 599, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_282 :
    sms3_00_evBoxOk 2 ⟨599, 600, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_283 :
    sms3_00_evBoxOk 2 ⟨600, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_284 :
    sms3_00_evBoxOk 2 ⟨601, 602, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_285 :
    sms3_00_evBoxOk 2 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_286 :
    sms3_00_evBoxOk 2 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_287 :
    sms3_00_evBoxOk 2 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_288 :
    sms3_00_evBoxOk 2 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_289 :
    sms3_00_evBoxOk 2 ⟨606, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_290 :
    sms3_00_evBoxOk 2 ⟨607, 608, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_291 :
    sms3_00_evBoxOk 2 ⟨608, 609, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_292 :
    sms3_00_evBoxOk 2 ⟨609, 610, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_293 :
    sms3_00_evBoxOk 2 ⟨610, 611, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_294 :
    sms3_00_evBoxOk 2 ⟨611, 612, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_295 :
    sms3_00_evBoxOk 2 ⟨612, 613, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_296 :
    sms3_00_evBoxOk 2 ⟨613, 614, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_297 :
    sms3_00_evBoxOk 2 ⟨614, 615, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_298 :
    sms3_00_evBoxOk 2 ⟨615, 616, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_299 :
    sms3_00_evBoxOk 2 ⟨616, 617, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_300 :
    sms3_00_evBoxOk 2 ⟨617, 618, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_301 :
    sms3_00_evBoxOk 2 ⟨618, 619, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_302 :
    sms3_00_evBoxOk 2 ⟨619, 620, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_303 :
    sms3_00_evBoxOk 2 ⟨620, 621, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_304 :
    sms3_00_evBoxOk 2 ⟨621, 622, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_305 :
    sms3_00_evBoxOk 2 ⟨622, 623, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_306 :
    sms3_00_evBoxOk 2 ⟨623, 624, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_307 :
    sms3_00_evBoxOk 2 ⟨624, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_308 :
    sms3_00_evBoxOk 2 ⟨625, 626, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_309 :
    sms3_00_evBoxOk 2 ⟨626, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_310 :
    sms3_00_evBoxOk 2 ⟨627, 628, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_311 :
    sms3_00_evBoxOk 2 ⟨628, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_312 :
    sms3_00_evBoxOk 2 ⟨629, 630, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_313 :
    sms3_00_evBoxOk 2 ⟨630, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_314 :
    sms3_00_evBoxOk 2 ⟨631, 632, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_315 :
    sms3_00_evBoxOk 2 ⟨316, 317, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_316 :
    sms3_00_evBoxOk 2 ⟨317, 318, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_317 :
    sms3_00_evBoxOk 2 ⟨318, 319, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_318 :
    sms3_00_evBoxOk 2 ⟨319, 320, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_319 :
    sms3_00_evBoxOk 2 ⟨320, 321, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_320 :
    sms3_00_evBoxOk 2 ⟨321, 322, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_321 :
    sms3_00_evBoxOk 2 ⟨322, 323, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_322 :
    sms3_00_evBoxOk 2 ⟨323, 324, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_323 :
    sms3_00_evBoxOk 2 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_324 :
    sms3_00_evBoxOk 2 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_325 :
    sms3_00_evBoxOk 2 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_326 :
    sms3_00_evBoxOk 2 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_327 :
    sms3_00_evBoxOk 2 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_328 :
    sms3_00_evBoxOk 2 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_329 :
    sms3_00_evBoxOk 2 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_330 :
    sms3_00_evBoxOk 2 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_331 :
    sms3_00_evBoxOk 2 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_332 :
    sms3_00_evBoxOk 2 ⟨333, 334, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_333 :
    sms3_00_evBoxOk 2 ⟨167, 168, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_334 :
    sms3_00_evBoxOk 2 ⟨168, 169, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_335 :
    sms3_00_evBoxOk 2 ⟨169, 170, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_336 :
    sms3_00_evBoxOk 2 ⟨170, 171, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_337 :
    sms3_00_evBoxOk 2 ⟨171, 172, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_338 :
    sms3_00_evBoxOk 2 ⟨172, 173, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_339 :
    sms3_00_evBoxOk 2 ⟨173, 174, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_340 :
    sms3_00_evBoxOk 2 ⟨174, 175, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_341 :
    sms3_00_evBoxOk 2 ⟨175, 176, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_342 :
    sms3_00_evBoxOk 2 ⟨176, 177, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_343 :
    sms3_00_evBoxOk 2 ⟨177, 178, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_344 :
    sms3_00_evBoxOk 2 ⟨178, 179, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_345 :
    sms3_00_evBoxOk 2 ⟨179, 180, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_346 :
    sms3_00_evBoxOk 2 ⟨180, 181, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_347 :
    sms3_00_evBoxOk 2 ⟨181, 182, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_348 :
    sms3_00_evBoxOk 2 ⟨182, 183, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_349 :
    sms3_00_evBoxOk 2 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_350 :
    sms3_00_evBoxOk 2 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_351 :
    sms3_00_evBoxOk 2 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_352 :
    sms3_00_evBoxOk 2 ⟨93, 94, 8, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_353 :
    sms3_00_evBoxOk 2 ⟨94, 95, 8, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_354 :
    sms3_00_evBoxOk 2 ⟨95, 96, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_355 :
    sms3_00_evBoxOk 2 ⟨96, 97, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_356 :
    sms3_00_evBoxOk 2 ⟨97, 98, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_357 :
    sms3_00_evBoxOk 2 ⟨98, 99, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_358 :
    sms3_00_evBoxOk 2 ⟨99, 100, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_359 :
    sms3_00_evBoxOk 2 ⟨100, 101, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_360 :
    sms3_00_evBoxOk 2 ⟨101, 102, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_361 :
    sms3_00_evBoxOk 2 ⟨102, 103, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_362 :
    sms3_00_evBoxOk 2 ⟨103, 104, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_363 :
    sms3_00_evBoxOk 2 ⟨104, 105, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_364 :
    sms3_00_evBoxOk 2 ⟨105, 106, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_365 :
    sms3_00_evBoxOk 2 ⟨106, 107, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_366 :
    sms3_00_evBoxOk 2 ⟨107, 108, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_367 :
    sms3_00_evBoxOk 2 ⟨108, 109, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_368 :
    sms3_00_evBoxOk 2 ⟨109, 110, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_369 :
    sms3_00_evBoxOk 2 ⟨110, 111, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_370 :
    sms3_00_evBoxOk 2 ⟨111, 112, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_371 :
    sms3_00_evBoxOk 2 ⟨112, 113, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_372 :
    sms3_00_evBoxOk 2 ⟨113, 115, 8, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_373 :
    sms3_00_evBoxOk 2 ⟨115, 117, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_374 :
    sms3_00_evBoxOk 2 ⟨117, 119, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_375 :
    sms3_00_evBoxOk 2 ⟨119, 121, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_376 :
    sms3_00_evBoxOk 2 ⟨121, 123, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_377 :
    sms3_00_evBoxOk 2 ⟨123, 125, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_378 :
    sms3_00_evBoxOk 2 ⟨125, 127, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_379 :
    sms3_00_evBoxOk 2 ⟨127, 129, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_380 :
    sms3_00_evBoxOk 2 ⟨129, 131, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_381 :
    sms3_00_evBoxOk 2 ⟨131, 133, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_382 :
    sms3_00_evBoxOk 2 ⟨133, 135, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_383 :
    sms3_00_evBoxOk 2 ⟨135, 137, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_384 :
    sms3_00_evBoxOk 2 ⟨137, 139, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_385 :
    sms3_00_evBoxOk 2 ⟨139, 141, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_386 :
    sms3_00_evBoxOk 2 ⟨141, 143, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_387 :
    sms3_00_evBoxOk 2 ⟨143, 145, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_388 :
    sms3_00_evBoxOk 2 ⟨145, 147, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_389 :
    sms3_00_evBoxOk 2 ⟨147, 149, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_390 :
    sms3_00_evBoxOk 2 ⟨149, 151, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_391 :
    sms3_00_evBoxOk 2 ⟨151, 153, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_392 :
    sms3_00_evBoxOk 2 ⟨153, 157, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_393 :
    sms3_00_evBoxOk 2 ⟨157, 161, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_394 :
    sms3_00_evBoxOk 2 ⟨161, 165, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_395 :
    sms3_00_evBoxOk 2 ⟨165, 169, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_396 :
    sms3_00_evBoxOk 2 ⟨169, 173, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_397 :
    sms3_00_evBoxOk 2 ⟨173, 177, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_398 :
    sms3_00_evBoxOk 2 ⟨177, 181, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_399 :
    sms3_00_evBoxOk 2 ⟨181, 185, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_400 :
    sms3_00_evBoxOk 2 ⟨185, 189, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_401 :
    sms3_00_evBoxOk 2 ⟨189, 193, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_402 :
    sms3_00_evBoxOk 2 ⟨193, 197, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_403 :
    sms3_00_evBoxOk 2 ⟨197, 201, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_404 :
    sms3_00_evBoxOk 2 ⟨201, 205, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_405 :
    sms3_00_evBoxOk 2 ⟨205, 209, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_406 :
    sms3_00_evBoxOk 2 ⟨209, 213, 8, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_407 :
    sms3_00_evBoxOk 2 ⟨213, 217, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_408 :
    sms3_00_evBoxOk 2 ⟨217, 221, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_409 :
    sms3_00_evBoxOk 2 ⟨221, 225, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_410 :
    sms3_00_evBoxOk 2 ⟨225, 229, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_411 :
    sms3_00_evBoxOk 2 ⟨229, 233, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_412 :
    sms3_00_evBoxOk 2 ⟨233, 237, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_413 :
    sms3_00_evBoxOk 2 ⟨237, 245, 8, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_414 :
    sms3_00_evBoxOk 2 ⟨245, 253, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_415 :
    sms3_00_evBoxOk 2 ⟨253, 261, 8, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_416 :
    sms3_00_evBoxOk 2 ⟨261, 269, 8, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_417 :
    sms3_00_evBoxOk 2 ⟨269, 277, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_418 :
    sms3_00_evBoxOk 2 ⟨277, 285, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_419 :
    sms3_00_evBoxOk 2 ⟨285, 293, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_420 :
    sms3_00_evBoxOk 2 ⟨293, 301, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_421 :
    sms3_00_evBoxOk 2 ⟨301, 309, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_422 :
    sms3_00_evBoxOk 2 ⟨309, 317, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_423 :
    sms3_00_evBoxOk 2 ⟨317, 325, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_424 :
    sms3_00_evBoxOk 2 ⟨325, 333, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_425 :
    sms3_00_evBoxOk 2 ⟨333, 341, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_426 :
    sms3_00_evBoxOk 2 ⟨341, 349, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_427 :
    sms3_00_evBoxOk 2 ⟨349, 357, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_428 :
    sms3_00_evBoxOk 2 ⟨357, 365, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_429 :
    sms3_00_evBoxOk 2 ⟨365, 373, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_430 :
    sms3_00_evBoxOk 2 ⟨373, 384, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev2_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      2 48 1
      533 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      2 48 1
      3 1 (sms3_00_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_59 <|
  hr
private theorem sms3_00_ev2_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      2 48 1
      687 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      2 48 1
      533 128 (sms3_00_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_119 <|
  hr
private theorem sms3_00_ev2_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      2 48 1
      395 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      2 48 1
      687 128 (sms3_00_ev2_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_179 <|
  hr
private theorem sms3_00_ev2_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      2 48 1
      515 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      2 48 1
      395 64 (sms3_00_ev2_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_239 <|
  hr
private theorem sms3_00_ev2_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      2 48 1
      617 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      2 48 1
      515 64 (sms3_00_ev2_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_299 <|
  hr
private theorem sms3_00_ev2_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      2 48 1
      101 8 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      2 48 1
      617 64 (sms3_00_ev2_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_359 <|
  hr
private theorem sms3_00_ev2_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      2 48 1
      293 8 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      2 48 1
      101 8 (sms3_00_ev2_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_419 <|
  hr
private theorem sms3_00_ev2_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      2 48 1
      293 8 sms3_00_ev2_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev2_430 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem sms3_00_ev2_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      2 48 1
      3 1 sms3_00_ev2_boxes = true :=
  sms3_00_ev2_ok_s0 <|
  sms3_00_ev2_ok_s1 <|
  sms3_00_ev2_ok_s2 <|
  sms3_00_ev2_ok_s3 <|
  sms3_00_ev2_ok_s4 <|
  sms3_00_ev2_ok_s5 <|
  sms3_00_ev2_ok_s6 <|
  sms3_00_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
