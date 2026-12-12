/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bCore

/-!
# Single Spin Chunk 0 for `[0.51735, 0.51770] x [1.4250, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `top_0b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_0b_sp2_0 :
    top_0b_boxOk 2 ⟨384, 385, 128, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_1 :
    top_0b_boxOk 2 ⟨385, 387, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_2 :
    top_0b_boxOk 2 ⟨387, 391, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_3 :
    top_0b_boxOk 2 ⟨391, 399, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_4 :
    top_0b_boxOk 2 ⟨399, 407, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_5 :
    top_0b_boxOk 2 ⟨407, 415, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_6 :
    top_0b_boxOk 2 ⟨415, 423, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_7 :
    top_0b_boxOk 2 ⟨423, 431, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_8 :
    top_0b_boxOk 2 ⟨431, 439, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_9 :
    top_0b_boxOk 2 ⟨439, 447, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_10 :
    top_0b_boxOk 2 ⟨447, 455, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_11 :
    top_0b_boxOk 2 ⟨455, 463, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_12 :
    top_0b_boxOk 2 ⟨463, 471, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_13 :
    top_0b_boxOk 2 ⟨471, 479, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_14 :
    top_0b_boxOk 2 ⟨479, 487, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_15 :
    top_0b_boxOk 2 ⟨487, 495, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_16 :
    top_0b_boxOk 2 ⟨495, 503, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_17 :
    top_0b_boxOk 2 ⟨503, 511, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_18 :
    top_0b_boxOk 2 ⟨511, 519, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_19 :
    top_0b_boxOk 2 ⟨519, 527, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_20 :
    top_0b_boxOk 2 ⟨527, 535, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_21 :
    top_0b_boxOk 2 ⟨535, 543, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_22 :
    top_0b_boxOk 2 ⟨543, 551, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_23 :
    top_0b_boxOk 2 ⟨551, 559, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_24 :
    top_0b_boxOk 2 ⟨559, 567, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_25 :
    top_0b_boxOk 2 ⟨567, 571, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_26 :
    top_0b_boxOk 2 ⟨571, 575, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_27 :
    top_0b_boxOk 2 ⟨575, 579, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_28 :
    top_0b_boxOk 2 ⟨579, 583, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_29 :
    top_0b_boxOk 2 ⟨583, 587, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_30 :
    top_0b_boxOk 2 ⟨587, 591, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_31 :
    top_0b_boxOk 2 ⟨591, 595, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_32 :
    top_0b_boxOk 2 ⟨595, 599, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_33 :
    top_0b_boxOk 2 ⟨599, 603, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_34 :
    top_0b_boxOk 2 ⟨603, 607, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_35 :
    top_0b_boxOk 2 ⟨607, 611, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_36 :
    top_0b_boxOk 2 ⟨611, 615, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_37 :
    top_0b_boxOk 2 ⟨615, 617, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_38 :
    top_0b_boxOk 2 ⟨617, 619, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_39 :
    top_0b_boxOk 2 ⟨619, 621, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_40 :
    top_0b_boxOk 2 ⟨621, 623, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_41 :
    top_0b_boxOk 2 ⟨623, 625, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_42 :
    top_0b_boxOk 2 ⟨625, 627, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_43 :
    top_0b_boxOk 2 ⟨627, 629, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_44 :
    top_0b_boxOk 2 ⟨629, 631, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_45 :
    top_0b_boxOk 2 ⟨631, 633, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_46 :
    top_0b_boxOk 2 ⟨633, 635, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_47 :
    top_0b_boxOk 2 ⟨635, 637, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_48 :
    top_0b_boxOk 2 ⟨637, 639, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_49 :
    top_0b_boxOk 2 ⟨639, 641, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_50 :
    top_0b_boxOk 2 ⟨641, 643, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_51 :
    top_0b_boxOk 2 ⟨643, 645, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_52 :
    top_0b_boxOk 2 ⟨645, 647, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_53 :
    top_0b_boxOk 2 ⟨647, 649, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_54 :
    top_0b_boxOk 2 ⟨649, 651, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_55 :
    top_0b_boxOk 2 ⟨651, 653, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_56 :
    top_0b_boxOk 2 ⟨653, 655, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_57 :
    top_0b_boxOk 2 ⟨655, 657, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_58 :
    top_0b_boxOk 2 ⟨657, 659, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_59 :
    top_0b_boxOk 2 ⟨659, 661, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_60 :
    top_0b_boxOk 2 ⟨661, 665, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_61 :
    top_0b_boxOk 2 ⟨665, 669, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_62 :
    top_0b_boxOk 2 ⟨669, 673, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_63 :
    top_0b_boxOk 2 ⟨673, 677, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_64 :
    top_0b_boxOk 2 ⟨677, 681, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_65 :
    top_0b_boxOk 2 ⟨681, 685, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_66 :
    top_0b_boxOk 2 ⟨685, 689, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_67 :
    top_0b_boxOk 2 ⟨689, 693, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_68 :
    top_0b_boxOk 2 ⟨693, 697, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_69 :
    top_0b_boxOk 2 ⟨697, 701, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_70 :
    top_0b_boxOk 2 ⟨701, 705, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_71 :
    top_0b_boxOk 2 ⟨705, 709, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_72 :
    top_0b_boxOk 2 ⟨709, 713, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_73 :
    top_0b_boxOk 2 ⟨713, 721, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_74 :
    top_0b_boxOk 2 ⟨721, 729, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_75 :
    top_0b_boxOk 2 ⟨729, 737, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_76 :
    top_0b_boxOk 2 ⟨737, 745, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_77 :
    top_0b_boxOk 2 ⟨745, 753, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_78 :
    top_0b_boxOk 2 ⟨753, 761, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_79 :
    top_0b_boxOk 2 ⟨761, 769, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_80 :
    top_0b_boxOk 2 ⟨769, 777, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_81 :
    top_0b_boxOk 2 ⟨777, 785, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_82 :
    top_0b_boxOk 2 ⟨785, 793, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_83 :
    top_0b_boxOk 2 ⟨793, 801, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_84 :
    top_0b_boxOk 2 ⟨801, 809, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_85 :
    top_0b_boxOk 2 ⟨809, 817, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_86 :
    top_0b_boxOk 2 ⟨817, 825, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_87 :
    top_0b_boxOk 2 ⟨825, 833, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_88 :
    top_0b_boxOk 2 ⟨833, 841, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_89 :
    top_0b_boxOk 2 ⟨841, 849, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_90 :
    top_0b_boxOk 2 ⟨849, 857, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_91 :
    top_0b_boxOk 2 ⟨857, 865, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_92 :
    top_0b_boxOk 2 ⟨865, 873, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_93 :
    top_0b_boxOk 2 ⟨873, 881, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_94 :
    top_0b_boxOk 2 ⟨881, 889, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_95 :
    top_0b_boxOk 2 ⟨889, 897, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_96 :
    top_0b_boxOk 2 ⟨897, 905, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_97 :
    top_0b_boxOk 2 ⟨905, 913, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_98 :
    top_0b_boxOk 2 ⟨913, 921, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_99 :
    top_0b_boxOk 2 ⟨921, 937, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_100 :
    top_0b_boxOk 2 ⟨937, 953, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_101 :
    top_0b_boxOk 2 ⟨953, 969, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_102 :
    top_0b_boxOk 2 ⟨969, 985, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_103 :
    top_0b_boxOk 2 ⟨985, 1001, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_104 :
    top_0b_boxOk 2 ⟨1001, 1017, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_105 :
    top_0b_boxOk 2 ⟨1017, 1033, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_106 :
    top_0b_boxOk 2 ⟨1033, 1049, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_107 :
    top_0b_boxOk 2 ⟨1049, 1065, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_108 :
    top_0b_boxOk 2 ⟨1065, 1081, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_109 :
    top_0b_boxOk 2 ⟨1081, 1097, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_110 :
    top_0b_boxOk 2 ⟨1097, 1113, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_111 :
    top_0b_boxOk 2 ⟨1113, 1129, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_112 :
    top_0b_boxOk 2 ⟨1129, 1145, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_113 :
    top_0b_boxOk 2 ⟨1145, 1161, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_114 :
    top_0b_boxOk 2 ⟨1161, 1177, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_115 :
    top_0b_boxOk 2 ⟨1177, 1193, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_116 :
    top_0b_boxOk 2 ⟨1193, 1209, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_117 :
    top_0b_boxOk 2 ⟨1209, 1225, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_118 :
    top_0b_boxOk 2 ⟨1225, 1241, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_119 :
    top_0b_boxOk 2 ⟨1241, 1257, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_120 :
    top_0b_boxOk 2 ⟨1257, 1273, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_121 :
    top_0b_boxOk 2 ⟨1273, 1289, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_122 :
    top_0b_boxOk 2 ⟨1289, 1305, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_123 :
    top_0b_boxOk 2 ⟨1305, 1321, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_124 :
    top_0b_boxOk 2 ⟨1321, 1337, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_125 :
    top_0b_boxOk 2 ⟨1337, 1369, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_126 :
    top_0b_boxOk 2 ⟨1369, 1401, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_127 :
    top_0b_boxOk 2 ⟨1401, 1433, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_128 :
    top_0b_boxOk 2 ⟨1433, 1465, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_129 :
    top_0b_boxOk 2 ⟨1465, 1497, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_130 :
    top_0b_boxOk 2 ⟨1497, 1529, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_131 :
    top_0b_boxOk 2 ⟨1529, 1561, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_132 :
    top_0b_boxOk 2 ⟨1561, 1593, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_133 :
    top_0b_boxOk 2 ⟨1593, 1625, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_134 :
    top_0b_boxOk 2 ⟨1625, 1657, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_135 :
    top_0b_boxOk 2 ⟨1657, 1689, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_136 :
    top_0b_boxOk 2 ⟨1689, 1721, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_137 :
    top_0b_boxOk 2 ⟨1721, 1753, 128, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_138 :
    top_0b_boxOk 2 ⟨1753, 1785, 128, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_139 :
    top_0b_boxOk 2 ⟨1785, 1817, 128, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_140 :
    top_0b_boxOk 2 ⟨1817, 1849, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_141 :
    top_0b_boxOk 2 ⟨1849, 1881, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_142 :
    top_0b_boxOk 2 ⟨1881, 1945, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_143 :
    top_0b_boxOk 2 ⟨1945, 2009, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_144 :
    top_0b_boxOk 2 ⟨2009, 2073, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_145 :
    top_0b_boxOk 2 ⟨2073, 2137, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_146 :
    top_0b_boxOk 2 ⟨2137, 2201, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_147 :
    top_0b_boxOk 2 ⟨2201, 2265, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_148 :
    top_0b_boxOk 2 ⟨2265, 2329, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_149 :
    top_0b_boxOk 2 ⟨2329, 2393, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_150 :
    top_0b_boxOk 2 ⟨2393, 2457, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_151 :
    top_0b_boxOk 2 ⟨2457, 2521, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_152 :
    top_0b_boxOk 2 ⟨2521, 2585, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_153 :
    top_0b_boxOk 2 ⟨2585, 2649, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_154 :
    top_0b_boxOk 2 ⟨2649, 2713, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_155 :
    top_0b_boxOk 2 ⟨2713, 2777, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_156 :
    top_0b_boxOk 2 ⟨2777, 2841, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_157 :
    top_0b_boxOk 2 ⟨2841, 2969, 128, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_158 :
    top_0b_boxOk 2 ⟨2969, 3097, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_159 :
    top_0b_boxOk 2 ⟨3097, 3225, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_160 :
    top_0b_boxOk 2 ⟨3225, 3353, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_161 :
    top_0b_boxOk 2 ⟨3353, 3481, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_162 :
    top_0b_boxOk 2 ⟨3481, 3609, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_163 :
    top_0b_boxOk 2 ⟨3609, 3737, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_164 :
    top_0b_boxOk 2 ⟨3737, 3865, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_165 :
    top_0b_boxOk 2 ⟨3865, 3993, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_166 :
    top_0b_boxOk 2 ⟨3993, 4121, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_167 :
    top_0b_boxOk 2 ⟨4121, 4249, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_168 :
    top_0b_boxOk 2 ⟨4249, 4377, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_169 :
    top_0b_boxOk 2 ⟨4377, 4505, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_170 :
    top_0b_boxOk 2 ⟨4505, 4761, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_171 :
    top_0b_boxOk 2 ⟨4761, 5017, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_172 :
    top_0b_boxOk 2 ⟨5017, 5273, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_173 :
    top_0b_boxOk 2 ⟨5273, 5529, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_174 :
    top_0b_boxOk 2 ⟨5529, 5785, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_175 :
    top_0b_boxOk 2 ⟨5785, 6041, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_176 :
    top_0b_boxOk 2 ⟨6041, 6297, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_177 :
    top_0b_boxOk 2 ⟨6297, 6553, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_178 :
    top_0b_boxOk 2 ⟨6553, 6809, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_179 :
    top_0b_boxOk 2 ⟨6809, 7065, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_180 :
    top_0b_boxOk 2 ⟨7065, 7321, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_181 :
    top_0b_boxOk 2 ⟨7321, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      2 60 1
      661 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      2 60 1
      3 1 (top_0b_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_59 <|
  hr
private theorem top_0b_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      2 60 1
      1257 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      2 60 1
      661 128 (top_0b_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_119 <|
  hr
private theorem top_0b_sp2_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      2 60 1
      7065 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      2 60 1
      1257 128 (top_0b_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_179 <|
  hr
private theorem top_0b_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      2 60 1
      7065 128 top_0b_sp2_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp2_181 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_0b_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      2 60 1
      3 1 top_0b_sp2_boxes = true :=
  top_0b_sp2_ok_s0 <|
  top_0b_sp2_ok_s1 <|
  top_0b_sp2_ok_s2 <|
  top_0b_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
