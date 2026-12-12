/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB406baCore

/-!
# Mixed Even Chunk 4 for `[0.517,0.5177]x[1.3525,1.355]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `b4_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_06ba_ev8_0 :
    b4_06ba_evBoxOk 8 ⟨576, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_1 :
    b4_06ba_evBoxOk 8 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_2 :
    b4_06ba_evBoxOk 8 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_3 :
    b4_06ba_evBoxOk 8 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_4 :
    b4_06ba_evBoxOk 8 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_5 :
    b4_06ba_evBoxOk 8 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_6 :
    b4_06ba_evBoxOk 8 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_7 :
    b4_06ba_evBoxOk 8 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_8 :
    b4_06ba_evBoxOk 8 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_9 :
    b4_06ba_evBoxOk 8 ⟨593, 595, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_10 :
    b4_06ba_evBoxOk 8 ⟨595, 597, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_11 :
    b4_06ba_evBoxOk 8 ⟨597, 599, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_12 :
    b4_06ba_evBoxOk 8 ⟨599, 601, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_13 :
    b4_06ba_evBoxOk 8 ⟨601, 603, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_14 :
    b4_06ba_evBoxOk 8 ⟨603, 605, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_15 :
    b4_06ba_evBoxOk 8 ⟨605, 607, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_16 :
    b4_06ba_evBoxOk 8 ⟨607, 609, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_17 :
    b4_06ba_evBoxOk 8 ⟨609, 611, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_18 :
    b4_06ba_evBoxOk 8 ⟨611, 613, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_19 :
    b4_06ba_evBoxOk 8 ⟨613, 615, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_20 :
    b4_06ba_evBoxOk 8 ⟨615, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_21 :
    b4_06ba_evBoxOk 8 ⟨617, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_22 :
    b4_06ba_evBoxOk 8 ⟨619, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_23 :
    b4_06ba_evBoxOk 8 ⟨621, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_24 :
    b4_06ba_evBoxOk 8 ⟨623, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_25 :
    b4_06ba_evBoxOk 8 ⟨625, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_26 :
    b4_06ba_evBoxOk 8 ⟨627, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_27 :
    b4_06ba_evBoxOk 8 ⟨629, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_28 :
    b4_06ba_evBoxOk 8 ⟨631, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_29 :
    b4_06ba_evBoxOk 8 ⟨633, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_30 :
    b4_06ba_evBoxOk 8 ⟨635, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_31 :
    b4_06ba_evBoxOk 8 ⟨637, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_32 :
    b4_06ba_evBoxOk 8 ⟨639, 641, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_33 :
    b4_06ba_evBoxOk 8 ⟨641, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_34 :
    b4_06ba_evBoxOk 8 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_35 :
    b4_06ba_evBoxOk 8 ⟨645, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_36 :
    b4_06ba_evBoxOk 8 ⟨647, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_37 :
    b4_06ba_evBoxOk 8 ⟨649, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_38 :
    b4_06ba_evBoxOk 8 ⟨651, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_39 :
    b4_06ba_evBoxOk 8 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_40 :
    b4_06ba_evBoxOk 8 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_41 :
    b4_06ba_evBoxOk 8 ⟨657, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_42 :
    b4_06ba_evBoxOk 8 ⟨659, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_43 :
    b4_06ba_evBoxOk 8 ⟨661, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_44 :
    b4_06ba_evBoxOk 8 ⟨663, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_45 :
    b4_06ba_evBoxOk 8 ⟨665, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_46 :
    b4_06ba_evBoxOk 8 ⟨667, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_47 :
    b4_06ba_evBoxOk 8 ⟨669, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_48 :
    b4_06ba_evBoxOk 8 ⟨671, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_49 :
    b4_06ba_evBoxOk 8 ⟨673, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_50 :
    b4_06ba_evBoxOk 8 ⟨675, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_51 :
    b4_06ba_evBoxOk 8 ⟨677, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_52 :
    b4_06ba_evBoxOk 8 ⟨679, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_53 :
    b4_06ba_evBoxOk 8 ⟨681, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_54 :
    b4_06ba_evBoxOk 8 ⟨683, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_55 :
    b4_06ba_evBoxOk 8 ⟨685, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_56 :
    b4_06ba_evBoxOk 8 ⟨687, 689, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_57 :
    b4_06ba_evBoxOk 8 ⟨689, 691, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_58 :
    b4_06ba_evBoxOk 8 ⟨691, 693, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_59 :
    b4_06ba_evBoxOk 8 ⟨693, 695, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_60 :
    b4_06ba_evBoxOk 8 ⟨695, 697, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_61 :
    b4_06ba_evBoxOk 8 ⟨697, 701, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_62 :
    b4_06ba_evBoxOk 8 ⟨701, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_63 :
    b4_06ba_evBoxOk 8 ⟨705, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_64 :
    b4_06ba_evBoxOk 8 ⟨709, 713, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_65 :
    b4_06ba_evBoxOk 8 ⟨713, 717, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_66 :
    b4_06ba_evBoxOk 8 ⟨717, 721, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_67 :
    b4_06ba_evBoxOk 8 ⟨721, 725, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_68 :
    b4_06ba_evBoxOk 8 ⟨725, 729, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_69 :
    b4_06ba_evBoxOk 8 ⟨729, 733, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_70 :
    b4_06ba_evBoxOk 8 ⟨733, 737, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_71 :
    b4_06ba_evBoxOk 8 ⟨737, 741, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_72 :
    b4_06ba_evBoxOk 8 ⟨741, 745, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_73 :
    b4_06ba_evBoxOk 8 ⟨745, 749, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_74 :
    b4_06ba_evBoxOk 8 ⟨749, 753, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_75 :
    b4_06ba_evBoxOk 8 ⟨753, 757, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_76 :
    b4_06ba_evBoxOk 8 ⟨757, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_77 :
    b4_06ba_evBoxOk 8 ⟨761, 765, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_78 :
    b4_06ba_evBoxOk 8 ⟨765, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_79 :
    b4_06ba_evBoxOk 8 ⟨769, 773, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_80 :
    b4_06ba_evBoxOk 8 ⟨773, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_81 :
    b4_06ba_evBoxOk 8 ⟨777, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_82 :
    b4_06ba_evBoxOk 8 ⟨781, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_83 :
    b4_06ba_evBoxOk 8 ⟨785, 789, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_84 :
    b4_06ba_evBoxOk 8 ⟨789, 793, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_85 :
    b4_06ba_evBoxOk 8 ⟨793, 797, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_86 :
    b4_06ba_evBoxOk 8 ⟨797, 801, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_87 :
    b4_06ba_evBoxOk 8 ⟨801, 805, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_88 :
    b4_06ba_evBoxOk 8 ⟨805, 809, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_89 :
    b4_06ba_evBoxOk 8 ⟨809, 817, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_90 :
    b4_06ba_evBoxOk 8 ⟨817, 825, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_91 :
    b4_06ba_evBoxOk 8 ⟨825, 833, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_92 :
    b4_06ba_evBoxOk 8 ⟨833, 841, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_93 :
    b4_06ba_evBoxOk 8 ⟨841, 849, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_94 :
    b4_06ba_evBoxOk 8 ⟨849, 857, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_95 :
    b4_06ba_evBoxOk 8 ⟨857, 865, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_96 :
    b4_06ba_evBoxOk 8 ⟨865, 873, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_97 :
    b4_06ba_evBoxOk 8 ⟨873, 881, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_98 :
    b4_06ba_evBoxOk 8 ⟨881, 889, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_99 :
    b4_06ba_evBoxOk 8 ⟨889, 897, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_100 :
    b4_06ba_evBoxOk 8 ⟨897, 905, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_101 :
    b4_06ba_evBoxOk 8 ⟨905, 913, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_102 :
    b4_06ba_evBoxOk 8 ⟨913, 921, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_103 :
    b4_06ba_evBoxOk 8 ⟨921, 929, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_104 :
    b4_06ba_evBoxOk 8 ⟨929, 937, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_105 :
    b4_06ba_evBoxOk 8 ⟨937, 945, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_106 :
    b4_06ba_evBoxOk 8 ⟨945, 953, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_107 :
    b4_06ba_evBoxOk 8 ⟨953, 961, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_108 :
    b4_06ba_evBoxOk 8 ⟨961, 969, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_109 :
    b4_06ba_evBoxOk 8 ⟨969, 977, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_110 :
    b4_06ba_evBoxOk 8 ⟨977, 985, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_111 :
    b4_06ba_evBoxOk 8 ⟨985, 993, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_112 :
    b4_06ba_evBoxOk 8 ⟨993, 1001, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_113 :
    b4_06ba_evBoxOk 8 ⟨1001, 1009, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_114 :
    b4_06ba_evBoxOk 8 ⟨1009, 1017, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_115 :
    b4_06ba_evBoxOk 8 ⟨1017, 1025, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_116 :
    b4_06ba_evBoxOk 8 ⟨1025, 1033, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_117 :
    b4_06ba_evBoxOk 8 ⟨1033, 1041, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_118 :
    b4_06ba_evBoxOk 8 ⟨1041, 1049, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_119 :
    b4_06ba_evBoxOk 8 ⟨1049, 1057, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_120 :
    b4_06ba_evBoxOk 8 ⟨1057, 1065, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_121 :
    b4_06ba_evBoxOk 8 ⟨1065, 1073, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_122 :
    b4_06ba_evBoxOk 8 ⟨1073, 1081, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_123 :
    b4_06ba_evBoxOk 8 ⟨1081, 1089, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_124 :
    b4_06ba_evBoxOk 8 ⟨1089, 1097, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_125 :
    b4_06ba_evBoxOk 8 ⟨1097, 1105, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_126 :
    b4_06ba_evBoxOk 8 ⟨1105, 1113, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_127 :
    b4_06ba_evBoxOk 8 ⟨1113, 1121, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_128 :
    b4_06ba_evBoxOk 8 ⟨1121, 1129, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_129 :
    b4_06ba_evBoxOk 8 ⟨1129, 1137, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_130 :
    b4_06ba_evBoxOk 8 ⟨1137, 1145, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_131 :
    b4_06ba_evBoxOk 8 ⟨1145, 1153, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_132 :
    b4_06ba_evBoxOk 8 ⟨1153, 1161, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_133 :
    b4_06ba_evBoxOk 8 ⟨1161, 1177, 64, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_134 :
    b4_06ba_evBoxOk 8 ⟨1177, 1193, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_135 :
    b4_06ba_evBoxOk 8 ⟨1193, 1209, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_136 :
    b4_06ba_evBoxOk 8 ⟨1209, 1225, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_137 :
    b4_06ba_evBoxOk 8 ⟨1225, 1241, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_138 :
    b4_06ba_evBoxOk 8 ⟨1241, 1257, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_139 :
    b4_06ba_evBoxOk 8 ⟨1257, 1273, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_140 :
    b4_06ba_evBoxOk 8 ⟨1273, 1289, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_141 :
    b4_06ba_evBoxOk 8 ⟨1289, 1305, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_142 :
    b4_06ba_evBoxOk 8 ⟨1305, 1321, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_143 :
    b4_06ba_evBoxOk 8 ⟨1321, 1337, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_144 :
    b4_06ba_evBoxOk 8 ⟨1337, 1353, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_145 :
    b4_06ba_evBoxOk 8 ⟨1353, 1369, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_146 :
    b4_06ba_evBoxOk 8 ⟨1369, 1385, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_147 :
    b4_06ba_evBoxOk 8 ⟨1385, 1401, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_148 :
    b4_06ba_evBoxOk 8 ⟨1401, 1417, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_149 :
    b4_06ba_evBoxOk 8 ⟨1417, 1433, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_150 :
    b4_06ba_evBoxOk 8 ⟨1433, 1449, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_151 :
    b4_06ba_evBoxOk 8 ⟨1449, 1465, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_152 :
    b4_06ba_evBoxOk 8 ⟨1465, 1481, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_153 :
    b4_06ba_evBoxOk 8 ⟨1481, 1513, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_154 :
    b4_06ba_evBoxOk 8 ⟨1513, 1545, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_155 :
    b4_06ba_evBoxOk 8 ⟨1545, 1577, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_156 :
    b4_06ba_evBoxOk 8 ⟨1577, 1609, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_157 :
    b4_06ba_evBoxOk 8 ⟨1609, 1641, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_158 :
    b4_06ba_evBoxOk 8 ⟨1641, 1673, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_159 :
    b4_06ba_evBoxOk 8 ⟨1673, 1705, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_160 :
    b4_06ba_evBoxOk 8 ⟨1705, 1737, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_161 :
    b4_06ba_evBoxOk 8 ⟨1737, 1769, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_162 :
    b4_06ba_evBoxOk 8 ⟨1769, 1801, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_163 :
    b4_06ba_evBoxOk 8 ⟨1801, 1833, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_164 :
    b4_06ba_evBoxOk 8 ⟨1833, 1865, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_165 :
    b4_06ba_evBoxOk 8 ⟨1865, 1897, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_166 :
    b4_06ba_evBoxOk 8 ⟨1897, 1929, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_167 :
    b4_06ba_evBoxOk 8 ⟨1929, 1961, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_168 :
    b4_06ba_evBoxOk 8 ⟨1961, 1993, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_169 :
    b4_06ba_evBoxOk 8 ⟨1993, 2025, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_170 :
    b4_06ba_evBoxOk 8 ⟨2025, 2057, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_171 :
    b4_06ba_evBoxOk 8 ⟨2057, 2089, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_172 :
    b4_06ba_evBoxOk 8 ⟨2089, 2153, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_173 :
    b4_06ba_evBoxOk 8 ⟨2153, 2217, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_174 :
    b4_06ba_evBoxOk 8 ⟨2217, 2281, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_175 :
    b4_06ba_evBoxOk 8 ⟨2281, 2345, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_176 :
    b4_06ba_evBoxOk 8 ⟨2345, 2409, 64, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_177 :
    b4_06ba_evBoxOk 8 ⟨2409, 2473, 64, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_178 :
    b4_06ba_evBoxOk 8 ⟨2473, 2537, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_179 :
    b4_06ba_evBoxOk 8 ⟨2537, 2601, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_180 :
    b4_06ba_evBoxOk 8 ⟨2601, 2665, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_181 :
    b4_06ba_evBoxOk 8 ⟨2665, 2729, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_182 :
    b4_06ba_evBoxOk 8 ⟨2729, 2793, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_183 :
    b4_06ba_evBoxOk 8 ⟨2793, 2857, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_184 :
    b4_06ba_evBoxOk 8 ⟨2857, 2921, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_185 :
    b4_06ba_evBoxOk 8 ⟨2921, 2985, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_186 :
    b4_06ba_evBoxOk 8 ⟨2985, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_06ba_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      8 48 1
      695 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      8 48 1
      9 1 (b4_06ba_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_59 <|
  hr
private theorem b4_06ba_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      8 48 1
      1057 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      8 48 1
      695 64 (b4_06ba_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_119 <|
  hr
private theorem b4_06ba_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      8 48 1
      2601 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      8 48 1
      1057 64 (b4_06ba_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_179 <|
  hr
private theorem b4_06ba_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      8 48 1
      2601 64 b4_06ba_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_06ba_ev8_186 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b4_06ba_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_06ba_m11 b4_06ba_m12 b4_06ba_m22
      b4_06ba_m11Col b4_06ba_m12Col b4_06ba_m22Col
      b4_06ba_hsI b4_06ba_hσI b4_06ba_heI
      8 48 1
      9 1 b4_06ba_ev8_boxes = true :=
  b4_06ba_ev8_ok_s0 <|
  b4_06ba_ev8_ok_s1 <|
  b4_06ba_ev8_ok_s2 <|
  b4_06ba_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
