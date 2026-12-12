/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A09aCore

/-!
# Mixed Even Chunk 2 for `[0.5105,0.512]x[1.15,1.155]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m5a_09a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_09a_ev4_0 :
    m5a_09a_evBoxOk 4 ⟨640, 641, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_1 :
    m5a_09a_evBoxOk 4 ⟨641, 643, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_2 :
    m5a_09a_evBoxOk 4 ⟨643, 645, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_3 :
    m5a_09a_evBoxOk 4 ⟨645, 649, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_4 :
    m5a_09a_evBoxOk 4 ⟨649, 653, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_5 :
    m5a_09a_evBoxOk 4 ⟨653, 657, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_6 :
    m5a_09a_evBoxOk 4 ⟨657, 661, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_7 :
    m5a_09a_evBoxOk 4 ⟨661, 665, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_8 :
    m5a_09a_evBoxOk 4 ⟨665, 669, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_9 :
    m5a_09a_evBoxOk 4 ⟨669, 673, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_10 :
    m5a_09a_evBoxOk 4 ⟨673, 677, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_11 :
    m5a_09a_evBoxOk 4 ⟨677, 681, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_12 :
    m5a_09a_evBoxOk 4 ⟨681, 685, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_13 :
    m5a_09a_evBoxOk 4 ⟨685, 689, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_14 :
    m5a_09a_evBoxOk 4 ⟨689, 693, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_15 :
    m5a_09a_evBoxOk 4 ⟨693, 697, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_16 :
    m5a_09a_evBoxOk 4 ⟨697, 701, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_17 :
    m5a_09a_evBoxOk 4 ⟨701, 705, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_18 :
    m5a_09a_evBoxOk 4 ⟨705, 709, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_19 :
    m5a_09a_evBoxOk 4 ⟨709, 713, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_20 :
    m5a_09a_evBoxOk 4 ⟨713, 717, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_21 :
    m5a_09a_evBoxOk 4 ⟨717, 721, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_22 :
    m5a_09a_evBoxOk 4 ⟨721, 725, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_23 :
    m5a_09a_evBoxOk 4 ⟨725, 729, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_24 :
    m5a_09a_evBoxOk 4 ⟨729, 733, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_25 :
    m5a_09a_evBoxOk 4 ⟨733, 737, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_26 :
    m5a_09a_evBoxOk 4 ⟨737, 741, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_27 :
    m5a_09a_evBoxOk 4 ⟨741, 745, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_28 :
    m5a_09a_evBoxOk 4 ⟨745, 749, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_29 :
    m5a_09a_evBoxOk 4 ⟨749, 753, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_30 :
    m5a_09a_evBoxOk 4 ⟨753, 757, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_31 :
    m5a_09a_evBoxOk 4 ⟨757, 761, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_32 :
    m5a_09a_evBoxOk 4 ⟨761, 765, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_33 :
    m5a_09a_evBoxOk 4 ⟨765, 769, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_34 :
    m5a_09a_evBoxOk 4 ⟨769, 773, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_35 :
    m5a_09a_evBoxOk 4 ⟨773, 777, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_36 :
    m5a_09a_evBoxOk 4 ⟨777, 781, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_37 :
    m5a_09a_evBoxOk 4 ⟨781, 785, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_38 :
    m5a_09a_evBoxOk 4 ⟨785, 789, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_39 :
    m5a_09a_evBoxOk 4 ⟨789, 793, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_40 :
    m5a_09a_evBoxOk 4 ⟨793, 797, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_41 :
    m5a_09a_evBoxOk 4 ⟨797, 801, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_42 :
    m5a_09a_evBoxOk 4 ⟨801, 809, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_43 :
    m5a_09a_evBoxOk 4 ⟨809, 817, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_44 :
    m5a_09a_evBoxOk 4 ⟨817, 825, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_45 :
    m5a_09a_evBoxOk 4 ⟨825, 833, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_46 :
    m5a_09a_evBoxOk 4 ⟨833, 841, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_47 :
    m5a_09a_evBoxOk 4 ⟨841, 849, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_48 :
    m5a_09a_evBoxOk 4 ⟨849, 857, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_49 :
    m5a_09a_evBoxOk 4 ⟨857, 865, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_50 :
    m5a_09a_evBoxOk 4 ⟨865, 873, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_51 :
    m5a_09a_evBoxOk 4 ⟨873, 881, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_52 :
    m5a_09a_evBoxOk 4 ⟨881, 889, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_53 :
    m5a_09a_evBoxOk 4 ⟨889, 897, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_54 :
    m5a_09a_evBoxOk 4 ⟨897, 905, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_55 :
    m5a_09a_evBoxOk 4 ⟨905, 913, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_56 :
    m5a_09a_evBoxOk 4 ⟨913, 921, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_57 :
    m5a_09a_evBoxOk 4 ⟨921, 929, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_58 :
    m5a_09a_evBoxOk 4 ⟨929, 937, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_59 :
    m5a_09a_evBoxOk 4 ⟨937, 945, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_60 :
    m5a_09a_evBoxOk 4 ⟨945, 953, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_61 :
    m5a_09a_evBoxOk 4 ⟨953, 961, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_62 :
    m5a_09a_evBoxOk 4 ⟨961, 969, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_63 :
    m5a_09a_evBoxOk 4 ⟨969, 977, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_64 :
    m5a_09a_evBoxOk 4 ⟨977, 985, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_65 :
    m5a_09a_evBoxOk 4 ⟨985, 993, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_66 :
    m5a_09a_evBoxOk 4 ⟨993, 1001, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_67 :
    m5a_09a_evBoxOk 4 ⟨1001, 1009, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_68 :
    m5a_09a_evBoxOk 4 ⟨1009, 1017, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_69 :
    m5a_09a_evBoxOk 4 ⟨1017, 1025, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_70 :
    m5a_09a_evBoxOk 4 ⟨1025, 1033, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_71 :
    m5a_09a_evBoxOk 4 ⟨1033, 1041, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_72 :
    m5a_09a_evBoxOk 4 ⟨1041, 1057, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_73 :
    m5a_09a_evBoxOk 4 ⟨1057, 1073, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_74 :
    m5a_09a_evBoxOk 4 ⟨1073, 1089, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_75 :
    m5a_09a_evBoxOk 4 ⟨1089, 1105, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_76 :
    m5a_09a_evBoxOk 4 ⟨1105, 1121, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_77 :
    m5a_09a_evBoxOk 4 ⟨1121, 1137, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_78 :
    m5a_09a_evBoxOk 4 ⟨1137, 1153, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_79 :
    m5a_09a_evBoxOk 4 ⟨1153, 1169, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_80 :
    m5a_09a_evBoxOk 4 ⟨1169, 1185, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_81 :
    m5a_09a_evBoxOk 4 ⟨1185, 1201, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_82 :
    m5a_09a_evBoxOk 4 ⟨1201, 1217, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_83 :
    m5a_09a_evBoxOk 4 ⟨1217, 1233, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_84 :
    m5a_09a_evBoxOk 4 ⟨1233, 1249, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_85 :
    m5a_09a_evBoxOk 4 ⟨1249, 1265, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_86 :
    m5a_09a_evBoxOk 4 ⟨1265, 1297, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_87 :
    m5a_09a_evBoxOk 4 ⟨1297, 1329, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_88 :
    m5a_09a_evBoxOk 4 ⟨1329, 1361, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_89 :
    m5a_09a_evBoxOk 4 ⟨1361, 1393, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_90 :
    m5a_09a_evBoxOk 4 ⟨1393, 1425, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_91 :
    m5a_09a_evBoxOk 4 ⟨1425, 1457, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_92 :
    m5a_09a_evBoxOk 4 ⟨1457, 1489, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_93 :
    m5a_09a_evBoxOk 4 ⟨1489, 1521, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_94 :
    m5a_09a_evBoxOk 4 ⟨1521, 1553, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_95 :
    m5a_09a_evBoxOk 4 ⟨1553, 1585, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_96 :
    m5a_09a_evBoxOk 4 ⟨1585, 1617, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_97 :
    m5a_09a_evBoxOk 4 ⟨1617, 1649, 128, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_98 :
    m5a_09a_evBoxOk 4 ⟨1649, 1681, 128, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_99 :
    m5a_09a_evBoxOk 4 ⟨1681, 1713, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_100 :
    m5a_09a_evBoxOk 4 ⟨1713, 1777, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_101 :
    m5a_09a_evBoxOk 4 ⟨1777, 1841, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_102 :
    m5a_09a_evBoxOk 4 ⟨1841, 1905, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_103 :
    m5a_09a_evBoxOk 4 ⟨1905, 1969, 128, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_104 :
    m5a_09a_evBoxOk 4 ⟨1969, 2033, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_105 :
    m5a_09a_evBoxOk 4 ⟨2033, 2097, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_106 :
    m5a_09a_evBoxOk 4 ⟨2097, 2161, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_107 :
    m5a_09a_evBoxOk 4 ⟨2161, 2225, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_108 :
    m5a_09a_evBoxOk 4 ⟨2225, 2289, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_109 :
    m5a_09a_evBoxOk 4 ⟨2289, 2353, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_110 :
    m5a_09a_evBoxOk 4 ⟨2353, 2417, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_111 :
    m5a_09a_evBoxOk 4 ⟨2417, 2481, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_112 :
    m5a_09a_evBoxOk 4 ⟨2481, 2545, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_113 :
    m5a_09a_evBoxOk 4 ⟨2545, 2609, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_114 :
    m5a_09a_evBoxOk 4 ⟨2609, 2673, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_115 :
    m5a_09a_evBoxOk 4 ⟨2673, 2801, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_116 :
    m5a_09a_evBoxOk 4 ⟨2801, 2929, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_117 :
    m5a_09a_evBoxOk 4 ⟨2929, 3057, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_118 :
    m5a_09a_evBoxOk 4 ⟨3057, 3185, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_119 :
    m5a_09a_evBoxOk 4 ⟨3185, 3313, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_120 :
    m5a_09a_evBoxOk 4 ⟨3313, 3441, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_121 :
    m5a_09a_evBoxOk 4 ⟨3441, 3569, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_122 :
    m5a_09a_evBoxOk 4 ⟨3569, 3697, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_123 :
    m5a_09a_evBoxOk 4 ⟨3697, 3825, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_124 :
    m5a_09a_evBoxOk 4 ⟨3825, 3953, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_125 :
    m5a_09a_evBoxOk 4 ⟨3953, 4081, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_126 :
    m5a_09a_evBoxOk 4 ⟨4081, 4209, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_127 :
    m5a_09a_evBoxOk 4 ⟨4209, 4337, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_128 :
    m5a_09a_evBoxOk 4 ⟨4337, 4465, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_129 :
    m5a_09a_evBoxOk 4 ⟨4465, 4593, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_130 :
    m5a_09a_evBoxOk 4 ⟨4593, 4721, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_131 :
    m5a_09a_evBoxOk 4 ⟨4721, 4849, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_132 :
    m5a_09a_evBoxOk 4 ⟨4849, 5105, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_133 :
    m5a_09a_evBoxOk 4 ⟨5105, 5120, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_09a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_09a_m11 m5a_09a_m12 m5a_09a_m22
      m5a_09a_m11Col m5a_09a_m12Col m5a_09a_m22Col
      m5a_09a_hsI m5a_09a_hσI m5a_09a_heI
      4 40 1
      945 128 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_09a_m11 m5a_09a_m12 m5a_09a_m22
      m5a_09a_m11Col m5a_09a_m12Col m5a_09a_m22Col
      m5a_09a_hsI m5a_09a_hσI m5a_09a_heI
      4 40 1
      5 1 (m5a_09a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_59 <|
  hr
private theorem m5a_09a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_09a_m11 m5a_09a_m12 m5a_09a_m22
      m5a_09a_m11Col m5a_09a_m12Col m5a_09a_m22Col
      m5a_09a_hsI m5a_09a_hσI m5a_09a_heI
      4 40 1
      3313 128 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_09a_m11 m5a_09a_m12 m5a_09a_m22
      m5a_09a_m11Col m5a_09a_m12Col m5a_09a_m22Col
      m5a_09a_hsI m5a_09a_hσI m5a_09a_heI
      4 40 1
      945 128 (m5a_09a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_119 <|
  hr
private theorem m5a_09a_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_09a_m11 m5a_09a_m12 m5a_09a_m22
      m5a_09a_m11Col m5a_09a_m12Col m5a_09a_m22Col
      m5a_09a_hsI m5a_09a_hσI m5a_09a_heI
      4 40 1
      3313 128 m5a_09a_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_09a_ev4_133 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5a_09a_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_09a_m11 m5a_09a_m12 m5a_09a_m22
      m5a_09a_m11Col m5a_09a_m12Col m5a_09a_m22Col
      m5a_09a_hsI m5a_09a_hσI m5a_09a_heI
      4 40 1
      5 1 m5a_09a_ev4_boxes = true :=
  m5a_09a_ev4_ok_s0 <|
  m5a_09a_ev4_ok_s1 <|
  m5a_09a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
