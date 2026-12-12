/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0805aCore

/-!
# Mixed Even Chunk 5 for `[0.516,0.5165]x[1.3985,1.399]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `m9t08_05a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_05a_ev10_0 :
    m9t08_05a_evBoxOk 10 ⟨704, 705, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_1 :
    m9t08_05a_evBoxOk 10 ⟨705, 706, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_2 :
    m9t08_05a_evBoxOk 10 ⟨706, 707, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_3 :
    m9t08_05a_evBoxOk 10 ⟨707, 708, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_4 :
    m9t08_05a_evBoxOk 10 ⟨708, 709, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_5 :
    m9t08_05a_evBoxOk 10 ⟨709, 710, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_6 :
    m9t08_05a_evBoxOk 10 ⟨710, 711, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_7 :
    m9t08_05a_evBoxOk 10 ⟨711, 712, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_8 :
    m9t08_05a_evBoxOk 10 ⟨712, 713, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_9 :
    m9t08_05a_evBoxOk 10 ⟨713, 715, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_10 :
    m9t08_05a_evBoxOk 10 ⟨715, 717, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_11 :
    m9t08_05a_evBoxOk 10 ⟨717, 719, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_12 :
    m9t08_05a_evBoxOk 10 ⟨719, 721, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_13 :
    m9t08_05a_evBoxOk 10 ⟨721, 723, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_14 :
    m9t08_05a_evBoxOk 10 ⟨723, 725, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_15 :
    m9t08_05a_evBoxOk 10 ⟨725, 727, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_16 :
    m9t08_05a_evBoxOk 10 ⟨727, 729, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_17 :
    m9t08_05a_evBoxOk 10 ⟨729, 731, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_18 :
    m9t08_05a_evBoxOk 10 ⟨731, 733, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_19 :
    m9t08_05a_evBoxOk 10 ⟨733, 735, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_20 :
    m9t08_05a_evBoxOk 10 ⟨735, 737, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_21 :
    m9t08_05a_evBoxOk 10 ⟨737, 741, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_22 :
    m9t08_05a_evBoxOk 10 ⟨741, 745, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_23 :
    m9t08_05a_evBoxOk 10 ⟨745, 749, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_24 :
    m9t08_05a_evBoxOk 10 ⟨749, 753, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_25 :
    m9t08_05a_evBoxOk 10 ⟨753, 757, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_26 :
    m9t08_05a_evBoxOk 10 ⟨757, 761, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_27 :
    m9t08_05a_evBoxOk 10 ⟨761, 765, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_28 :
    m9t08_05a_evBoxOk 10 ⟨765, 769, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_29 :
    m9t08_05a_evBoxOk 10 ⟨769, 773, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_30 :
    m9t08_05a_evBoxOk 10 ⟨773, 777, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_31 :
    m9t08_05a_evBoxOk 10 ⟨777, 781, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_32 :
    m9t08_05a_evBoxOk 10 ⟨781, 785, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_33 :
    m9t08_05a_evBoxOk 10 ⟨785, 789, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_34 :
    m9t08_05a_evBoxOk 10 ⟨789, 793, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_35 :
    m9t08_05a_evBoxOk 10 ⟨793, 797, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_36 :
    m9t08_05a_evBoxOk 10 ⟨797, 801, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_37 :
    m9t08_05a_evBoxOk 10 ⟨801, 805, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_38 :
    m9t08_05a_evBoxOk 10 ⟨805, 809, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_39 :
    m9t08_05a_evBoxOk 10 ⟨809, 813, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_40 :
    m9t08_05a_evBoxOk 10 ⟨813, 817, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_41 :
    m9t08_05a_evBoxOk 10 ⟨817, 821, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_42 :
    m9t08_05a_evBoxOk 10 ⟨821, 825, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_43 :
    m9t08_05a_evBoxOk 10 ⟨825, 829, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_44 :
    m9t08_05a_evBoxOk 10 ⟨829, 833, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_45 :
    m9t08_05a_evBoxOk 10 ⟨833, 837, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_46 :
    m9t08_05a_evBoxOk 10 ⟨837, 841, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_47 :
    m9t08_05a_evBoxOk 10 ⟨841, 845, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_48 :
    m9t08_05a_evBoxOk 10 ⟨845, 849, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_49 :
    m9t08_05a_evBoxOk 10 ⟨849, 853, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_50 :
    m9t08_05a_evBoxOk 10 ⟨853, 857, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_51 :
    m9t08_05a_evBoxOk 10 ⟨857, 861, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_52 :
    m9t08_05a_evBoxOk 10 ⟨861, 865, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_53 :
    m9t08_05a_evBoxOk 10 ⟨865, 873, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_54 :
    m9t08_05a_evBoxOk 10 ⟨873, 881, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_55 :
    m9t08_05a_evBoxOk 10 ⟨881, 889, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_56 :
    m9t08_05a_evBoxOk 10 ⟨889, 897, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_57 :
    m9t08_05a_evBoxOk 10 ⟨897, 905, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_58 :
    m9t08_05a_evBoxOk 10 ⟨905, 913, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_59 :
    m9t08_05a_evBoxOk 10 ⟨913, 921, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_60 :
    m9t08_05a_evBoxOk 10 ⟨921, 929, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_61 :
    m9t08_05a_evBoxOk 10 ⟨929, 937, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_62 :
    m9t08_05a_evBoxOk 10 ⟨937, 945, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_63 :
    m9t08_05a_evBoxOk 10 ⟨945, 953, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_64 :
    m9t08_05a_evBoxOk 10 ⟨953, 961, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_65 :
    m9t08_05a_evBoxOk 10 ⟨961, 969, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_66 :
    m9t08_05a_evBoxOk 10 ⟨969, 977, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_67 :
    m9t08_05a_evBoxOk 10 ⟨977, 985, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_68 :
    m9t08_05a_evBoxOk 10 ⟨985, 993, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_69 :
    m9t08_05a_evBoxOk 10 ⟨993, 1001, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_70 :
    m9t08_05a_evBoxOk 10 ⟨1001, 1009, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_71 :
    m9t08_05a_evBoxOk 10 ⟨1009, 1017, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_72 :
    m9t08_05a_evBoxOk 10 ⟨1017, 1025, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_73 :
    m9t08_05a_evBoxOk 10 ⟨1025, 1033, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_74 :
    m9t08_05a_evBoxOk 10 ⟨1033, 1049, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_75 :
    m9t08_05a_evBoxOk 10 ⟨1049, 1065, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_76 :
    m9t08_05a_evBoxOk 10 ⟨1065, 1081, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_77 :
    m9t08_05a_evBoxOk 10 ⟨1081, 1097, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_78 :
    m9t08_05a_evBoxOk 10 ⟨1097, 1113, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_79 :
    m9t08_05a_evBoxOk 10 ⟨1113, 1129, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_80 :
    m9t08_05a_evBoxOk 10 ⟨1129, 1145, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_81 :
    m9t08_05a_evBoxOk 10 ⟨1145, 1161, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_82 :
    m9t08_05a_evBoxOk 10 ⟨1161, 1177, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_83 :
    m9t08_05a_evBoxOk 10 ⟨1177, 1193, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_84 :
    m9t08_05a_evBoxOk 10 ⟨1193, 1209, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_85 :
    m9t08_05a_evBoxOk 10 ⟨1209, 1225, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_86 :
    m9t08_05a_evBoxOk 10 ⟨1225, 1241, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_87 :
    m9t08_05a_evBoxOk 10 ⟨1241, 1257, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_88 :
    m9t08_05a_evBoxOk 10 ⟨1257, 1273, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_89 :
    m9t08_05a_evBoxOk 10 ⟨1273, 1289, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_90 :
    m9t08_05a_evBoxOk 10 ⟨1289, 1305, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_91 :
    m9t08_05a_evBoxOk 10 ⟨1305, 1337, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_92 :
    m9t08_05a_evBoxOk 10 ⟨1337, 1369, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_93 :
    m9t08_05a_evBoxOk 10 ⟨1369, 1401, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_94 :
    m9t08_05a_evBoxOk 10 ⟨1401, 1433, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_95 :
    m9t08_05a_evBoxOk 10 ⟨1433, 1465, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_96 :
    m9t08_05a_evBoxOk 10 ⟨1465, 1497, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_97 :
    m9t08_05a_evBoxOk 10 ⟨1497, 1529, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_98 :
    m9t08_05a_evBoxOk 10 ⟨1529, 1561, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_99 :
    m9t08_05a_evBoxOk 10 ⟨1561, 1593, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_100 :
    m9t08_05a_evBoxOk 10 ⟨1593, 1625, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_101 :
    m9t08_05a_evBoxOk 10 ⟨1625, 1657, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_102 :
    m9t08_05a_evBoxOk 10 ⟨1657, 1689, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_103 :
    m9t08_05a_evBoxOk 10 ⟨1689, 1721, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_104 :
    m9t08_05a_evBoxOk 10 ⟨1721, 1753, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_105 :
    m9t08_05a_evBoxOk 10 ⟨1753, 1785, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_106 :
    m9t08_05a_evBoxOk 10 ⟨1785, 1817, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_107 :
    m9t08_05a_evBoxOk 10 ⟨1817, 1849, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_108 :
    m9t08_05a_evBoxOk 10 ⟨1849, 1913, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_109 :
    m9t08_05a_evBoxOk 10 ⟨1913, 1977, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_110 :
    m9t08_05a_evBoxOk 10 ⟨1977, 2041, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_111 :
    m9t08_05a_evBoxOk 10 ⟨2041, 2105, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_112 :
    m9t08_05a_evBoxOk 10 ⟨2105, 2169, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_113 :
    m9t08_05a_evBoxOk 10 ⟨2169, 2233, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_114 :
    m9t08_05a_evBoxOk 10 ⟨2233, 2297, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_115 :
    m9t08_05a_evBoxOk 10 ⟨2297, 2361, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_116 :
    m9t08_05a_evBoxOk 10 ⟨2361, 2425, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_117 :
    m9t08_05a_evBoxOk 10 ⟨2425, 2489, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_118 :
    m9t08_05a_evBoxOk 10 ⟨2489, 2553, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_119 :
    m9t08_05a_evBoxOk 10 ⟨2553, 2617, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_120 :
    m9t08_05a_evBoxOk 10 ⟨2617, 2681, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_121 :
    m9t08_05a_evBoxOk 10 ⟨2681, 2745, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_122 :
    m9t08_05a_evBoxOk 10 ⟨2745, 2809, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_123 :
    m9t08_05a_evBoxOk 10 ⟨2809, 2873, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_124 :
    m9t08_05a_evBoxOk 10 ⟨2873, 2937, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_125 :
    m9t08_05a_evBoxOk 10 ⟨2937, 3065, 64, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_126 :
    m9t08_05a_evBoxOk 10 ⟨3065, 3193, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_127 :
    m9t08_05a_evBoxOk 10 ⟨3193, 3321, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_128 :
    m9t08_05a_evBoxOk 10 ⟨3321, 3449, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_129 :
    m9t08_05a_evBoxOk 10 ⟨3449, 3577, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_130 :
    m9t08_05a_evBoxOk 10 ⟨3577, 3705, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_131 :
    m9t08_05a_evBoxOk 10 ⟨3705, 3840, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_05a_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05a_m11 m9t08_05a_m12 m9t08_05a_m22
      m9t08_05a_m11Col m9t08_05a_m12Col m9t08_05a_m22Col
      m9t08_05a_hsI m9t08_05a_hσI m9t08_05a_heI
      10 60 1
      921 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05a_m11 m9t08_05a_m12 m9t08_05a_m22
      m9t08_05a_m11Col m9t08_05a_m12Col m9t08_05a_m22Col
      m9t08_05a_hsI m9t08_05a_hσI m9t08_05a_heI
      10 60 1
      11 1 (m9t08_05a_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_59 <|
  hr
private theorem m9t08_05a_ev10_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05a_m11 m9t08_05a_m12 m9t08_05a_m22
      m9t08_05a_m11Col m9t08_05a_m12Col m9t08_05a_m22Col
      m9t08_05a_hsI m9t08_05a_hσI m9t08_05a_heI
      10 60 1
      2617 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05a_m11 m9t08_05a_m12 m9t08_05a_m22
      m9t08_05a_m11Col m9t08_05a_m12Col m9t08_05a_m22Col
      m9t08_05a_hsI m9t08_05a_hσI m9t08_05a_heI
      10 60 1
      921 64 (m9t08_05a_ev10_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_119 <|
  hr
private theorem m9t08_05a_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05a_m11 m9t08_05a_m12 m9t08_05a_m22
      m9t08_05a_m11Col m9t08_05a_m12Col m9t08_05a_m22Col
      m9t08_05a_hsI m9t08_05a_hσI m9t08_05a_heI
      10 60 1
      2617 64 m9t08_05a_ev10_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_05a_ev10_131 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t08_05a_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_05a_m11 m9t08_05a_m12 m9t08_05a_m22
      m9t08_05a_m11Col m9t08_05a_m12Col m9t08_05a_m22Col
      m9t08_05a_hsI m9t08_05a_hσI m9t08_05a_heI
      10 60 1
      11 1 m9t08_05a_ev10_boxes = true :=
  m9t08_05a_ev10_ok_s0 <|
  m9t08_05a_ev10_ok_s1 <|
  m9t08_05a_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
