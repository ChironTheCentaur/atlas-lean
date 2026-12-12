/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB405aaCore

/-!
# Mixed Even Chunk 3 for `[0.517,0.5177]x[1.345,1.3475]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b4_05aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_05aa_ev6_0 :
    b4_05aa_evBoxOk 6 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_1 :
    b4_05aa_evBoxOk 6 ⟨449, 450, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_2 :
    b4_05aa_evBoxOk 6 ⟨450, 451, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_3 :
    b4_05aa_evBoxOk 6 ⟨451, 452, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_4 :
    b4_05aa_evBoxOk 6 ⟨452, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_5 :
    b4_05aa_evBoxOk 6 ⟨453, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_6 :
    b4_05aa_evBoxOk 6 ⟨455, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_7 :
    b4_05aa_evBoxOk 6 ⟨457, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_8 :
    b4_05aa_evBoxOk 6 ⟨459, 461, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_9 :
    b4_05aa_evBoxOk 6 ⟨461, 463, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_10 :
    b4_05aa_evBoxOk 6 ⟨463, 465, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_11 :
    b4_05aa_evBoxOk 6 ⟨465, 467, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_12 :
    b4_05aa_evBoxOk 6 ⟨467, 469, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_13 :
    b4_05aa_evBoxOk 6 ⟨469, 471, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_14 :
    b4_05aa_evBoxOk 6 ⟨471, 473, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_15 :
    b4_05aa_evBoxOk 6 ⟨473, 475, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_16 :
    b4_05aa_evBoxOk 6 ⟨475, 477, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_17 :
    b4_05aa_evBoxOk 6 ⟨477, 479, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_18 :
    b4_05aa_evBoxOk 6 ⟨479, 481, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_19 :
    b4_05aa_evBoxOk 6 ⟨481, 483, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_20 :
    b4_05aa_evBoxOk 6 ⟨483, 485, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_21 :
    b4_05aa_evBoxOk 6 ⟨485, 489, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_22 :
    b4_05aa_evBoxOk 6 ⟨489, 493, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_23 :
    b4_05aa_evBoxOk 6 ⟨493, 497, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_24 :
    b4_05aa_evBoxOk 6 ⟨497, 501, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_25 :
    b4_05aa_evBoxOk 6 ⟨501, 505, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_26 :
    b4_05aa_evBoxOk 6 ⟨505, 509, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_27 :
    b4_05aa_evBoxOk 6 ⟨509, 513, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_28 :
    b4_05aa_evBoxOk 6 ⟨513, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_29 :
    b4_05aa_evBoxOk 6 ⟨517, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_30 :
    b4_05aa_evBoxOk 6 ⟨521, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_31 :
    b4_05aa_evBoxOk 6 ⟨525, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_32 :
    b4_05aa_evBoxOk 6 ⟨529, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_33 :
    b4_05aa_evBoxOk 6 ⟨533, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_34 :
    b4_05aa_evBoxOk 6 ⟨537, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_35 :
    b4_05aa_evBoxOk 6 ⟨541, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_36 :
    b4_05aa_evBoxOk 6 ⟨545, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_37 :
    b4_05aa_evBoxOk 6 ⟨549, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_38 :
    b4_05aa_evBoxOk 6 ⟨553, 557, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_39 :
    b4_05aa_evBoxOk 6 ⟨557, 559, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_40 :
    b4_05aa_evBoxOk 6 ⟨559, 561, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_41 :
    b4_05aa_evBoxOk 6 ⟨561, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_42 :
    b4_05aa_evBoxOk 6 ⟨563, 565, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_43 :
    b4_05aa_evBoxOk 6 ⟨565, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_44 :
    b4_05aa_evBoxOk 6 ⟨567, 569, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_45 :
    b4_05aa_evBoxOk 6 ⟨569, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_46 :
    b4_05aa_evBoxOk 6 ⟨571, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_47 :
    b4_05aa_evBoxOk 6 ⟨573, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_48 :
    b4_05aa_evBoxOk 6 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_49 :
    b4_05aa_evBoxOk 6 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_50 :
    b4_05aa_evBoxOk 6 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_51 :
    b4_05aa_evBoxOk 6 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_52 :
    b4_05aa_evBoxOk 6 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_53 :
    b4_05aa_evBoxOk 6 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_54 :
    b4_05aa_evBoxOk 6 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_55 :
    b4_05aa_evBoxOk 6 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_56 :
    b4_05aa_evBoxOk 6 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_57 :
    b4_05aa_evBoxOk 6 ⟨593, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_58 :
    b4_05aa_evBoxOk 6 ⟨595, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_59 :
    b4_05aa_evBoxOk 6 ⟨597, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_60 :
    b4_05aa_evBoxOk 6 ⟨599, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_61 :
    b4_05aa_evBoxOk 6 ⟨601, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_62 :
    b4_05aa_evBoxOk 6 ⟨603, 605, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_63 :
    b4_05aa_evBoxOk 6 ⟨605, 607, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_64 :
    b4_05aa_evBoxOk 6 ⟨607, 609, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_65 :
    b4_05aa_evBoxOk 6 ⟨609, 611, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_66 :
    b4_05aa_evBoxOk 6 ⟨611, 613, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_67 :
    b4_05aa_evBoxOk 6 ⟨613, 615, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_68 :
    b4_05aa_evBoxOk 6 ⟨615, 617, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_69 :
    b4_05aa_evBoxOk 6 ⟨617, 619, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_70 :
    b4_05aa_evBoxOk 6 ⟨619, 621, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_71 :
    b4_05aa_evBoxOk 6 ⟨621, 623, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_72 :
    b4_05aa_evBoxOk 6 ⟨623, 625, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_73 :
    b4_05aa_evBoxOk 6 ⟨625, 627, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_74 :
    b4_05aa_evBoxOk 6 ⟨627, 629, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_75 :
    b4_05aa_evBoxOk 6 ⟨629, 631, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_76 :
    b4_05aa_evBoxOk 6 ⟨631, 633, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_77 :
    b4_05aa_evBoxOk 6 ⟨633, 635, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_78 :
    b4_05aa_evBoxOk 6 ⟨635, 637, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_79 :
    b4_05aa_evBoxOk 6 ⟨637, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_80 :
    b4_05aa_evBoxOk 6 ⟨639, 641, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_81 :
    b4_05aa_evBoxOk 6 ⟨641, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_82 :
    b4_05aa_evBoxOk 6 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_83 :
    b4_05aa_evBoxOk 6 ⟨645, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_84 :
    b4_05aa_evBoxOk 6 ⟨647, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_85 :
    b4_05aa_evBoxOk 6 ⟨649, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_86 :
    b4_05aa_evBoxOk 6 ⟨651, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_87 :
    b4_05aa_evBoxOk 6 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_88 :
    b4_05aa_evBoxOk 6 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_89 :
    b4_05aa_evBoxOk 6 ⟨657, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_90 :
    b4_05aa_evBoxOk 6 ⟨659, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_91 :
    b4_05aa_evBoxOk 6 ⟨661, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_92 :
    b4_05aa_evBoxOk 6 ⟨663, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_93 :
    b4_05aa_evBoxOk 6 ⟨665, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_94 :
    b4_05aa_evBoxOk 6 ⟨667, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_95 :
    b4_05aa_evBoxOk 6 ⟨669, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_96 :
    b4_05aa_evBoxOk 6 ⟨671, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_97 :
    b4_05aa_evBoxOk 6 ⟨673, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_98 :
    b4_05aa_evBoxOk 6 ⟨675, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_99 :
    b4_05aa_evBoxOk 6 ⟨677, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_100 :
    b4_05aa_evBoxOk 6 ⟨679, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_101 :
    b4_05aa_evBoxOk 6 ⟨681, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_102 :
    b4_05aa_evBoxOk 6 ⟨683, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_103 :
    b4_05aa_evBoxOk 6 ⟨685, 687, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_104 :
    b4_05aa_evBoxOk 6 ⟨687, 689, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_105 :
    b4_05aa_evBoxOk 6 ⟨689, 691, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_106 :
    b4_05aa_evBoxOk 6 ⟨691, 693, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_107 :
    b4_05aa_evBoxOk 6 ⟨693, 697, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_108 :
    b4_05aa_evBoxOk 6 ⟨697, 701, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_109 :
    b4_05aa_evBoxOk 6 ⟨701, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_110 :
    b4_05aa_evBoxOk 6 ⟨705, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_111 :
    b4_05aa_evBoxOk 6 ⟨709, 713, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_112 :
    b4_05aa_evBoxOk 6 ⟨713, 717, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_113 :
    b4_05aa_evBoxOk 6 ⟨717, 721, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_114 :
    b4_05aa_evBoxOk 6 ⟨721, 725, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_115 :
    b4_05aa_evBoxOk 6 ⟨725, 729, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_116 :
    b4_05aa_evBoxOk 6 ⟨729, 733, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_117 :
    b4_05aa_evBoxOk 6 ⟨733, 737, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_118 :
    b4_05aa_evBoxOk 6 ⟨737, 741, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_119 :
    b4_05aa_evBoxOk 6 ⟨741, 745, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_120 :
    b4_05aa_evBoxOk 6 ⟨745, 749, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_121 :
    b4_05aa_evBoxOk 6 ⟨749, 753, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_122 :
    b4_05aa_evBoxOk 6 ⟨753, 757, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_123 :
    b4_05aa_evBoxOk 6 ⟨757, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_124 :
    b4_05aa_evBoxOk 6 ⟨761, 765, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_125 :
    b4_05aa_evBoxOk 6 ⟨765, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_126 :
    b4_05aa_evBoxOk 6 ⟨769, 773, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_127 :
    b4_05aa_evBoxOk 6 ⟨773, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_128 :
    b4_05aa_evBoxOk 6 ⟨777, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_129 :
    b4_05aa_evBoxOk 6 ⟨781, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_130 :
    b4_05aa_evBoxOk 6 ⟨785, 789, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_131 :
    b4_05aa_evBoxOk 6 ⟨789, 793, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_132 :
    b4_05aa_evBoxOk 6 ⟨793, 797, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_133 :
    b4_05aa_evBoxOk 6 ⟨797, 801, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_134 :
    b4_05aa_evBoxOk 6 ⟨801, 805, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_135 :
    b4_05aa_evBoxOk 6 ⟨805, 809, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_136 :
    b4_05aa_evBoxOk 6 ⟨809, 813, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_137 :
    b4_05aa_evBoxOk 6 ⟨813, 817, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_138 :
    b4_05aa_evBoxOk 6 ⟨817, 821, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_139 :
    b4_05aa_evBoxOk 6 ⟨821, 825, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_140 :
    b4_05aa_evBoxOk 6 ⟨825, 829, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_141 :
    b4_05aa_evBoxOk 6 ⟨829, 833, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_142 :
    b4_05aa_evBoxOk 6 ⟨833, 837, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_143 :
    b4_05aa_evBoxOk 6 ⟨837, 841, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_144 :
    b4_05aa_evBoxOk 6 ⟨841, 845, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_145 :
    b4_05aa_evBoxOk 6 ⟨845, 849, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_146 :
    b4_05aa_evBoxOk 6 ⟨849, 853, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_147 :
    b4_05aa_evBoxOk 6 ⟨853, 857, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_148 :
    b4_05aa_evBoxOk 6 ⟨857, 861, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_149 :
    b4_05aa_evBoxOk 6 ⟨861, 865, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_150 :
    b4_05aa_evBoxOk 6 ⟨865, 873, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_151 :
    b4_05aa_evBoxOk 6 ⟨873, 881, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_152 :
    b4_05aa_evBoxOk 6 ⟨881, 889, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_153 :
    b4_05aa_evBoxOk 6 ⟨889, 897, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_154 :
    b4_05aa_evBoxOk 6 ⟨897, 905, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_155 :
    b4_05aa_evBoxOk 6 ⟨905, 913, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_156 :
    b4_05aa_evBoxOk 6 ⟨913, 921, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_157 :
    b4_05aa_evBoxOk 6 ⟨921, 929, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_158 :
    b4_05aa_evBoxOk 6 ⟨929, 937, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_159 :
    b4_05aa_evBoxOk 6 ⟨937, 945, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_160 :
    b4_05aa_evBoxOk 6 ⟨945, 953, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_161 :
    b4_05aa_evBoxOk 6 ⟨953, 961, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_162 :
    b4_05aa_evBoxOk 6 ⟨961, 969, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_163 :
    b4_05aa_evBoxOk 6 ⟨969, 977, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_164 :
    b4_05aa_evBoxOk 6 ⟨977, 985, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_165 :
    b4_05aa_evBoxOk 6 ⟨985, 993, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_166 :
    b4_05aa_evBoxOk 6 ⟨993, 1001, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_167 :
    b4_05aa_evBoxOk 6 ⟨1001, 1009, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_168 :
    b4_05aa_evBoxOk 6 ⟨1009, 1017, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_169 :
    b4_05aa_evBoxOk 6 ⟨1017, 1025, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_170 :
    b4_05aa_evBoxOk 6 ⟨1025, 1033, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_171 :
    b4_05aa_evBoxOk 6 ⟨1033, 1041, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_172 :
    b4_05aa_evBoxOk 6 ⟨1041, 1049, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_173 :
    b4_05aa_evBoxOk 6 ⟨1049, 1057, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_174 :
    b4_05aa_evBoxOk 6 ⟨1057, 1073, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_175 :
    b4_05aa_evBoxOk 6 ⟨1073, 1089, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_176 :
    b4_05aa_evBoxOk 6 ⟨1089, 1105, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_177 :
    b4_05aa_evBoxOk 6 ⟨1105, 1121, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_178 :
    b4_05aa_evBoxOk 6 ⟨1121, 1137, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_179 :
    b4_05aa_evBoxOk 6 ⟨1137, 1153, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_180 :
    b4_05aa_evBoxOk 6 ⟨1153, 1169, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_181 :
    b4_05aa_evBoxOk 6 ⟨1169, 1185, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_182 :
    b4_05aa_evBoxOk 6 ⟨1185, 1201, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_183 :
    b4_05aa_evBoxOk 6 ⟨1201, 1217, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_184 :
    b4_05aa_evBoxOk 6 ⟨1217, 1233, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_185 :
    b4_05aa_evBoxOk 6 ⟨1233, 1249, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_186 :
    b4_05aa_evBoxOk 6 ⟨1249, 1265, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_187 :
    b4_05aa_evBoxOk 6 ⟨1265, 1281, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_188 :
    b4_05aa_evBoxOk 6 ⟨1281, 1297, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_189 :
    b4_05aa_evBoxOk 6 ⟨1297, 1313, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_190 :
    b4_05aa_evBoxOk 6 ⟨1313, 1329, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_191 :
    b4_05aa_evBoxOk 6 ⟨1329, 1345, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_192 :
    b4_05aa_evBoxOk 6 ⟨1345, 1361, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_193 :
    b4_05aa_evBoxOk 6 ⟨1361, 1377, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_194 :
    b4_05aa_evBoxOk 6 ⟨1377, 1409, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_195 :
    b4_05aa_evBoxOk 6 ⟨1409, 1441, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_196 :
    b4_05aa_evBoxOk 6 ⟨1441, 1473, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_197 :
    b4_05aa_evBoxOk 6 ⟨1473, 1505, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_198 :
    b4_05aa_evBoxOk 6 ⟨1505, 1537, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_199 :
    b4_05aa_evBoxOk 6 ⟨1537, 1569, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_200 :
    b4_05aa_evBoxOk 6 ⟨1569, 1601, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_201 :
    b4_05aa_evBoxOk 6 ⟨1601, 1633, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_202 :
    b4_05aa_evBoxOk 6 ⟨1633, 1665, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_203 :
    b4_05aa_evBoxOk 6 ⟨1665, 1697, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_204 :
    b4_05aa_evBoxOk 6 ⟨1697, 1729, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_205 :
    b4_05aa_evBoxOk 6 ⟨1729, 1761, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_206 :
    b4_05aa_evBoxOk 6 ⟨1761, 1793, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_207 :
    b4_05aa_evBoxOk 6 ⟨1793, 1825, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_208 :
    b4_05aa_evBoxOk 6 ⟨1825, 1857, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_209 :
    b4_05aa_evBoxOk 6 ⟨1857, 1889, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_210 :
    b4_05aa_evBoxOk 6 ⟨1889, 1921, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_211 :
    b4_05aa_evBoxOk 6 ⟨1921, 1953, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_212 :
    b4_05aa_evBoxOk 6 ⟨1953, 1985, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_213 :
    b4_05aa_evBoxOk 6 ⟨1985, 2017, 64, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_214 :
    b4_05aa_evBoxOk 6 ⟨2017, 2081, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_215 :
    b4_05aa_evBoxOk 6 ⟨2081, 2145, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_216 :
    b4_05aa_evBoxOk 6 ⟨2145, 2209, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_217 :
    b4_05aa_evBoxOk 6 ⟨2209, 2273, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_218 :
    b4_05aa_evBoxOk 6 ⟨2273, 2337, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_219 :
    b4_05aa_evBoxOk 6 ⟨2337, 2401, 64, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_220 :
    b4_05aa_evBoxOk 6 ⟨2401, 2465, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_221 :
    b4_05aa_evBoxOk 6 ⟨2465, 2529, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_222 :
    b4_05aa_evBoxOk 6 ⟨2529, 2593, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_223 :
    b4_05aa_evBoxOk 6 ⟨2593, 2657, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_224 :
    b4_05aa_evBoxOk 6 ⟨2657, 2721, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_225 :
    b4_05aa_evBoxOk 6 ⟨2721, 2785, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_226 :
    b4_05aa_evBoxOk 6 ⟨2785, 2849, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_227 :
    b4_05aa_evBoxOk 6 ⟨2849, 2913, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_228 :
    b4_05aa_evBoxOk 6 ⟨2913, 2977, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_229 :
    b4_05aa_evBoxOk 6 ⟨2977, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_05aa_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05aa_m11 b4_05aa_m12 b4_05aa_m22
      b4_05aa_m11Col b4_05aa_m12Col b4_05aa_m22Col
      b4_05aa_hsI b4_05aa_hσI b4_05aa_heI
      6 48 1
      599 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05aa_m11 b4_05aa_m12 b4_05aa_m22
      b4_05aa_m11Col b4_05aa_m12Col b4_05aa_m22Col
      b4_05aa_hsI b4_05aa_hσI b4_05aa_heI
      6 48 1
      7 1 (b4_05aa_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_59 <|
  hr
private theorem b4_05aa_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05aa_m11 b4_05aa_m12 b4_05aa_m22
      b4_05aa_m11Col b4_05aa_m12Col b4_05aa_m22Col
      b4_05aa_hsI b4_05aa_hσI b4_05aa_heI
      6 48 1
      745 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05aa_m11 b4_05aa_m12 b4_05aa_m22
      b4_05aa_m11Col b4_05aa_m12Col b4_05aa_m22Col
      b4_05aa_hsI b4_05aa_hσI b4_05aa_heI
      6 48 1
      599 64 (b4_05aa_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_119 <|
  hr
private theorem b4_05aa_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05aa_m11 b4_05aa_m12 b4_05aa_m22
      b4_05aa_m11Col b4_05aa_m12Col b4_05aa_m22Col
      b4_05aa_hsI b4_05aa_hσI b4_05aa_heI
      6 48 1
      1153 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05aa_m11 b4_05aa_m12 b4_05aa_m22
      b4_05aa_m11Col b4_05aa_m12Col b4_05aa_m22Col
      b4_05aa_hsI b4_05aa_hσI b4_05aa_heI
      6 48 1
      745 64 (b4_05aa_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_179 <|
  hr
private theorem b4_05aa_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05aa_m11 b4_05aa_m12 b4_05aa_m22
      b4_05aa_m11Col b4_05aa_m12Col b4_05aa_m22Col
      b4_05aa_hsI b4_05aa_hσI b4_05aa_heI
      6 48 1
      1153 64 b4_05aa_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_05aa_ev6_229 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b4_05aa_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_05aa_m11 b4_05aa_m12 b4_05aa_m22
      b4_05aa_m11Col b4_05aa_m12Col b4_05aa_m22Col
      b4_05aa_hsI b4_05aa_hσI b4_05aa_heI
      6 48 1
      7 1 b4_05aa_ev6_boxes = true :=
  b4_05aa_ev6_ok_s0 <|
  b4_05aa_ev6_ok_s1 <|
  b4_05aa_ev6_ok_s2 <|
  b4_05aa_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
