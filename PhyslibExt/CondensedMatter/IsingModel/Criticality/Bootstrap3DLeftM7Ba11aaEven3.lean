/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba11aaCore

/-!
# Mixed Even Chunk 3 for `[0.5135,0.51425]x[1.3,1.3025]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m7ba_11aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_11aa_ev6_0 :
    m7ba_11aa_evBoxOk 6 ⟨448, 449, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_1 :
    m7ba_11aa_evBoxOk 6 ⟨449, 451, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_2 :
    m7ba_11aa_evBoxOk 6 ⟨451, 453, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_3 :
    m7ba_11aa_evBoxOk 6 ⟨453, 455, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_4 :
    m7ba_11aa_evBoxOk 6 ⟨455, 457, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_5 :
    m7ba_11aa_evBoxOk 6 ⟨457, 459, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_6 :
    m7ba_11aa_evBoxOk 6 ⟨459, 463, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_7 :
    m7ba_11aa_evBoxOk 6 ⟨463, 467, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_8 :
    m7ba_11aa_evBoxOk 6 ⟨467, 471, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_9 :
    m7ba_11aa_evBoxOk 6 ⟨471, 475, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_10 :
    m7ba_11aa_evBoxOk 6 ⟨475, 479, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_11 :
    m7ba_11aa_evBoxOk 6 ⟨479, 483, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_12 :
    m7ba_11aa_evBoxOk 6 ⟨483, 487, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_13 :
    m7ba_11aa_evBoxOk 6 ⟨487, 491, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_14 :
    m7ba_11aa_evBoxOk 6 ⟨491, 495, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_15 :
    m7ba_11aa_evBoxOk 6 ⟨495, 499, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_16 :
    m7ba_11aa_evBoxOk 6 ⟨499, 503, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_17 :
    m7ba_11aa_evBoxOk 6 ⟨503, 507, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_18 :
    m7ba_11aa_evBoxOk 6 ⟨507, 511, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_19 :
    m7ba_11aa_evBoxOk 6 ⟨511, 515, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_20 :
    m7ba_11aa_evBoxOk 6 ⟨515, 519, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_21 :
    m7ba_11aa_evBoxOk 6 ⟨519, 523, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_22 :
    m7ba_11aa_evBoxOk 6 ⟨523, 527, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_23 :
    m7ba_11aa_evBoxOk 6 ⟨527, 531, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_24 :
    m7ba_11aa_evBoxOk 6 ⟨531, 535, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_25 :
    m7ba_11aa_evBoxOk 6 ⟨535, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_26 :
    m7ba_11aa_evBoxOk 6 ⟨539, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_27 :
    m7ba_11aa_evBoxOk 6 ⟨543, 547, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_28 :
    m7ba_11aa_evBoxOk 6 ⟨547, 551, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_29 :
    m7ba_11aa_evBoxOk 6 ⟨551, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_30 :
    m7ba_11aa_evBoxOk 6 ⟨555, 559, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_31 :
    m7ba_11aa_evBoxOk 6 ⟨559, 563, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_32 :
    m7ba_11aa_evBoxOk 6 ⟨563, 567, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_33 :
    m7ba_11aa_evBoxOk 6 ⟨567, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_34 :
    m7ba_11aa_evBoxOk 6 ⟨571, 575, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_35 :
    m7ba_11aa_evBoxOk 6 ⟨575, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_36 :
    m7ba_11aa_evBoxOk 6 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_37 :
    m7ba_11aa_evBoxOk 6 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_38 :
    m7ba_11aa_evBoxOk 6 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_39 :
    m7ba_11aa_evBoxOk 6 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_40 :
    m7ba_11aa_evBoxOk 6 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_41 :
    m7ba_11aa_evBoxOk 6 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_42 :
    m7ba_11aa_evBoxOk 6 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_43 :
    m7ba_11aa_evBoxOk 6 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_44 :
    m7ba_11aa_evBoxOk 6 ⟨593, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_45 :
    m7ba_11aa_evBoxOk 6 ⟨595, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_46 :
    m7ba_11aa_evBoxOk 6 ⟨597, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_47 :
    m7ba_11aa_evBoxOk 6 ⟨599, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_48 :
    m7ba_11aa_evBoxOk 6 ⟨601, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_49 :
    m7ba_11aa_evBoxOk 6 ⟨603, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_50 :
    m7ba_11aa_evBoxOk 6 ⟨605, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_51 :
    m7ba_11aa_evBoxOk 6 ⟨607, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_52 :
    m7ba_11aa_evBoxOk 6 ⟨609, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_53 :
    m7ba_11aa_evBoxOk 6 ⟨611, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_54 :
    m7ba_11aa_evBoxOk 6 ⟨613, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_55 :
    m7ba_11aa_evBoxOk 6 ⟨615, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_56 :
    m7ba_11aa_evBoxOk 6 ⟨617, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_57 :
    m7ba_11aa_evBoxOk 6 ⟨619, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_58 :
    m7ba_11aa_evBoxOk 6 ⟨621, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_59 :
    m7ba_11aa_evBoxOk 6 ⟨623, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_60 :
    m7ba_11aa_evBoxOk 6 ⟨625, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_61 :
    m7ba_11aa_evBoxOk 6 ⟨627, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_62 :
    m7ba_11aa_evBoxOk 6 ⟨629, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_63 :
    m7ba_11aa_evBoxOk 6 ⟨631, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_64 :
    m7ba_11aa_evBoxOk 6 ⟨633, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_65 :
    m7ba_11aa_evBoxOk 6 ⟨635, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_66 :
    m7ba_11aa_evBoxOk 6 ⟨637, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_67 :
    m7ba_11aa_evBoxOk 6 ⟨639, 641, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_68 :
    m7ba_11aa_evBoxOk 6 ⟨641, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_69 :
    m7ba_11aa_evBoxOk 6 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_70 :
    m7ba_11aa_evBoxOk 6 ⟨645, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_71 :
    m7ba_11aa_evBoxOk 6 ⟨647, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_72 :
    m7ba_11aa_evBoxOk 6 ⟨649, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_73 :
    m7ba_11aa_evBoxOk 6 ⟨651, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_74 :
    m7ba_11aa_evBoxOk 6 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_75 :
    m7ba_11aa_evBoxOk 6 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_76 :
    m7ba_11aa_evBoxOk 6 ⟨657, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_77 :
    m7ba_11aa_evBoxOk 6 ⟨659, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_78 :
    m7ba_11aa_evBoxOk 6 ⟨661, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_79 :
    m7ba_11aa_evBoxOk 6 ⟨663, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_80 :
    m7ba_11aa_evBoxOk 6 ⟨665, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_81 :
    m7ba_11aa_evBoxOk 6 ⟨667, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_82 :
    m7ba_11aa_evBoxOk 6 ⟨669, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_83 :
    m7ba_11aa_evBoxOk 6 ⟨671, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_84 :
    m7ba_11aa_evBoxOk 6 ⟨673, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_85 :
    m7ba_11aa_evBoxOk 6 ⟨675, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_86 :
    m7ba_11aa_evBoxOk 6 ⟨677, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_87 :
    m7ba_11aa_evBoxOk 6 ⟨679, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_88 :
    m7ba_11aa_evBoxOk 6 ⟨681, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_89 :
    m7ba_11aa_evBoxOk 6 ⟨683, 685, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_90 :
    m7ba_11aa_evBoxOk 6 ⟨685, 689, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_91 :
    m7ba_11aa_evBoxOk 6 ⟨689, 693, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_92 :
    m7ba_11aa_evBoxOk 6 ⟨693, 697, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_93 :
    m7ba_11aa_evBoxOk 6 ⟨697, 701, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_94 :
    m7ba_11aa_evBoxOk 6 ⟨701, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_95 :
    m7ba_11aa_evBoxOk 6 ⟨705, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_96 :
    m7ba_11aa_evBoxOk 6 ⟨709, 713, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_97 :
    m7ba_11aa_evBoxOk 6 ⟨713, 717, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_98 :
    m7ba_11aa_evBoxOk 6 ⟨717, 721, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_99 :
    m7ba_11aa_evBoxOk 6 ⟨721, 725, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_100 :
    m7ba_11aa_evBoxOk 6 ⟨725, 729, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_101 :
    m7ba_11aa_evBoxOk 6 ⟨729, 733, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_102 :
    m7ba_11aa_evBoxOk 6 ⟨733, 737, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_103 :
    m7ba_11aa_evBoxOk 6 ⟨737, 741, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_104 :
    m7ba_11aa_evBoxOk 6 ⟨741, 745, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_105 :
    m7ba_11aa_evBoxOk 6 ⟨745, 749, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_106 :
    m7ba_11aa_evBoxOk 6 ⟨749, 753, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_107 :
    m7ba_11aa_evBoxOk 6 ⟨753, 757, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_108 :
    m7ba_11aa_evBoxOk 6 ⟨757, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_109 :
    m7ba_11aa_evBoxOk 6 ⟨761, 765, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_110 :
    m7ba_11aa_evBoxOk 6 ⟨765, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_111 :
    m7ba_11aa_evBoxOk 6 ⟨769, 773, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_112 :
    m7ba_11aa_evBoxOk 6 ⟨773, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_113 :
    m7ba_11aa_evBoxOk 6 ⟨777, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_114 :
    m7ba_11aa_evBoxOk 6 ⟨781, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_115 :
    m7ba_11aa_evBoxOk 6 ⟨785, 789, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_116 :
    m7ba_11aa_evBoxOk 6 ⟨789, 793, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_117 :
    m7ba_11aa_evBoxOk 6 ⟨793, 797, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_118 :
    m7ba_11aa_evBoxOk 6 ⟨797, 805, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_119 :
    m7ba_11aa_evBoxOk 6 ⟨805, 813, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_120 :
    m7ba_11aa_evBoxOk 6 ⟨813, 821, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_121 :
    m7ba_11aa_evBoxOk 6 ⟨821, 829, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_122 :
    m7ba_11aa_evBoxOk 6 ⟨829, 837, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_123 :
    m7ba_11aa_evBoxOk 6 ⟨837, 845, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_124 :
    m7ba_11aa_evBoxOk 6 ⟨845, 853, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_125 :
    m7ba_11aa_evBoxOk 6 ⟨853, 861, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_126 :
    m7ba_11aa_evBoxOk 6 ⟨861, 869, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_127 :
    m7ba_11aa_evBoxOk 6 ⟨869, 877, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_128 :
    m7ba_11aa_evBoxOk 6 ⟨877, 885, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_129 :
    m7ba_11aa_evBoxOk 6 ⟨885, 893, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_130 :
    m7ba_11aa_evBoxOk 6 ⟨893, 901, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_131 :
    m7ba_11aa_evBoxOk 6 ⟨901, 909, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_132 :
    m7ba_11aa_evBoxOk 6 ⟨909, 917, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_133 :
    m7ba_11aa_evBoxOk 6 ⟨917, 925, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_134 :
    m7ba_11aa_evBoxOk 6 ⟨925, 933, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_135 :
    m7ba_11aa_evBoxOk 6 ⟨933, 941, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_136 :
    m7ba_11aa_evBoxOk 6 ⟨941, 949, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_137 :
    m7ba_11aa_evBoxOk 6 ⟨949, 957, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_138 :
    m7ba_11aa_evBoxOk 6 ⟨957, 965, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_139 :
    m7ba_11aa_evBoxOk 6 ⟨965, 973, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_140 :
    m7ba_11aa_evBoxOk 6 ⟨973, 981, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_141 :
    m7ba_11aa_evBoxOk 6 ⟨981, 997, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_142 :
    m7ba_11aa_evBoxOk 6 ⟨997, 1013, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_143 :
    m7ba_11aa_evBoxOk 6 ⟨1013, 1029, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_144 :
    m7ba_11aa_evBoxOk 6 ⟨1029, 1045, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_145 :
    m7ba_11aa_evBoxOk 6 ⟨1045, 1061, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_146 :
    m7ba_11aa_evBoxOk 6 ⟨1061, 1077, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_147 :
    m7ba_11aa_evBoxOk 6 ⟨1077, 1093, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_148 :
    m7ba_11aa_evBoxOk 6 ⟨1093, 1109, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_149 :
    m7ba_11aa_evBoxOk 6 ⟨1109, 1125, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_150 :
    m7ba_11aa_evBoxOk 6 ⟨1125, 1141, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_151 :
    m7ba_11aa_evBoxOk 6 ⟨1141, 1157, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_152 :
    m7ba_11aa_evBoxOk 6 ⟨1157, 1173, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_153 :
    m7ba_11aa_evBoxOk 6 ⟨1173, 1189, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_154 :
    m7ba_11aa_evBoxOk 6 ⟨1189, 1205, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_155 :
    m7ba_11aa_evBoxOk 6 ⟨1205, 1221, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_156 :
    m7ba_11aa_evBoxOk 6 ⟨1221, 1237, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_157 :
    m7ba_11aa_evBoxOk 6 ⟨1237, 1253, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_158 :
    m7ba_11aa_evBoxOk 6 ⟨1253, 1269, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_159 :
    m7ba_11aa_evBoxOk 6 ⟨1269, 1285, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_160 :
    m7ba_11aa_evBoxOk 6 ⟨1285, 1317, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_161 :
    m7ba_11aa_evBoxOk 6 ⟨1317, 1349, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_162 :
    m7ba_11aa_evBoxOk 6 ⟨1349, 1381, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_163 :
    m7ba_11aa_evBoxOk 6 ⟨1381, 1413, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_164 :
    m7ba_11aa_evBoxOk 6 ⟨1413, 1445, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_165 :
    m7ba_11aa_evBoxOk 6 ⟨1445, 1477, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_166 :
    m7ba_11aa_evBoxOk 6 ⟨1477, 1509, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_167 :
    m7ba_11aa_evBoxOk 6 ⟨1509, 1541, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_168 :
    m7ba_11aa_evBoxOk 6 ⟨1541, 1573, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_169 :
    m7ba_11aa_evBoxOk 6 ⟨1573, 1605, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_170 :
    m7ba_11aa_evBoxOk 6 ⟨1605, 1637, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_171 :
    m7ba_11aa_evBoxOk 6 ⟨1637, 1669, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_172 :
    m7ba_11aa_evBoxOk 6 ⟨1669, 1701, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_173 :
    m7ba_11aa_evBoxOk 6 ⟨1701, 1733, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_174 :
    m7ba_11aa_evBoxOk 6 ⟨1733, 1765, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_175 :
    m7ba_11aa_evBoxOk 6 ⟨1765, 1797, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_176 :
    m7ba_11aa_evBoxOk 6 ⟨1797, 1829, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_177 :
    m7ba_11aa_evBoxOk 6 ⟨1829, 1861, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_178 :
    m7ba_11aa_evBoxOk 6 ⟨1861, 1893, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_179 :
    m7ba_11aa_evBoxOk 6 ⟨1893, 1957, 64, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_180 :
    m7ba_11aa_evBoxOk 6 ⟨1957, 2021, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_181 :
    m7ba_11aa_evBoxOk 6 ⟨2021, 2085, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_182 :
    m7ba_11aa_evBoxOk 6 ⟨2085, 2149, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_183 :
    m7ba_11aa_evBoxOk 6 ⟨2149, 2213, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_184 :
    m7ba_11aa_evBoxOk 6 ⟨2213, 2277, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_185 :
    m7ba_11aa_evBoxOk 6 ⟨2277, 2341, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_186 :
    m7ba_11aa_evBoxOk 6 ⟨2341, 2405, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_187 :
    m7ba_11aa_evBoxOk 6 ⟨2405, 2469, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_188 :
    m7ba_11aa_evBoxOk 6 ⟨2469, 2533, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_189 :
    m7ba_11aa_evBoxOk 6 ⟨2533, 2597, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_190 :
    m7ba_11aa_evBoxOk 6 ⟨2597, 2661, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_191 :
    m7ba_11aa_evBoxOk 6 ⟨2661, 2725, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_192 :
    m7ba_11aa_evBoxOk 6 ⟨2725, 2789, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_193 :
    m7ba_11aa_evBoxOk 6 ⟨2789, 2853, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_194 :
    m7ba_11aa_evBoxOk 6 ⟨2853, 2917, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_195 :
    m7ba_11aa_evBoxOk 6 ⟨2917, 2981, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_196 :
    m7ba_11aa_evBoxOk 6 ⟨2981, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7ba_11aa_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11aa_m11 m7ba_11aa_m12 m7ba_11aa_m22
      m7ba_11aa_m11Col m7ba_11aa_m12Col m7ba_11aa_m22Col
      m7ba_11aa_hsI m7ba_11aa_hσI m7ba_11aa_heI
      6 48 1
      625 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11aa_m11 m7ba_11aa_m12 m7ba_11aa_m22
      m7ba_11aa_m11Col m7ba_11aa_m12Col m7ba_11aa_m22Col
      m7ba_11aa_hsI m7ba_11aa_hσI m7ba_11aa_heI
      6 48 1
      7 1 (m7ba_11aa_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_59 <|
  hr
private theorem m7ba_11aa_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11aa_m11 m7ba_11aa_m12 m7ba_11aa_m22
      m7ba_11aa_m11Col m7ba_11aa_m12Col m7ba_11aa_m22Col
      m7ba_11aa_hsI m7ba_11aa_hσI m7ba_11aa_heI
      6 48 1
      813 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11aa_m11 m7ba_11aa_m12 m7ba_11aa_m22
      m7ba_11aa_m11Col m7ba_11aa_m12Col m7ba_11aa_m22Col
      m7ba_11aa_hsI m7ba_11aa_hσI m7ba_11aa_heI
      6 48 1
      625 64 (m7ba_11aa_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_119 <|
  hr
private theorem m7ba_11aa_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11aa_m11 m7ba_11aa_m12 m7ba_11aa_m22
      m7ba_11aa_m11Col m7ba_11aa_m12Col m7ba_11aa_m22Col
      m7ba_11aa_hsI m7ba_11aa_hσI m7ba_11aa_heI
      6 48 1
      1957 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11aa_m11 m7ba_11aa_m12 m7ba_11aa_m22
      m7ba_11aa_m11Col m7ba_11aa_m12Col m7ba_11aa_m22Col
      m7ba_11aa_hsI m7ba_11aa_hσI m7ba_11aa_heI
      6 48 1
      813 64 (m7ba_11aa_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_179 <|
  hr
private theorem m7ba_11aa_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11aa_m11 m7ba_11aa_m12 m7ba_11aa_m22
      m7ba_11aa_m11Col m7ba_11aa_m12Col m7ba_11aa_m22Col
      m7ba_11aa_hsI m7ba_11aa_hσI m7ba_11aa_heI
      6 48 1
      1957 64 m7ba_11aa_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7ba_11aa_ev6_196 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7ba_11aa_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_11aa_m11 m7ba_11aa_m12 m7ba_11aa_m22
      m7ba_11aa_m11Col m7ba_11aa_m12Col m7ba_11aa_m22Col
      m7ba_11aa_hsI m7ba_11aa_hσI m7ba_11aa_heI
      6 48 1
      7 1 m7ba_11aa_ev6_boxes = true :=
  m7ba_11aa_ev6_ok_s0 <|
  m7ba_11aa_ev6_ok_s1 <|
  m7ba_11aa_ev6_ok_s2 <|
  m7ba_11aa_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
