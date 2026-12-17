/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0806aCore

/-!
# Mixed Even Chunk 5 for `[0.516,0.5165]x[1.399,1.3995]` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `m9t08_06a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_06a_ev10_0 :
    m9t08_06a_evBoxOk 10 ⟨704, 705, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_1 :
    m9t08_06a_evBoxOk 10 ⟨705, 706, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_2 :
    m9t08_06a_evBoxOk 10 ⟨706, 707, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_3 :
    m9t08_06a_evBoxOk 10 ⟨707, 708, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_4 :
    m9t08_06a_evBoxOk 10 ⟨708, 709, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_5 :
    m9t08_06a_evBoxOk 10 ⟨709, 710, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_6 :
    m9t08_06a_evBoxOk 10 ⟨710, 711, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_7 :
    m9t08_06a_evBoxOk 10 ⟨711, 712, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_8 :
    m9t08_06a_evBoxOk 10 ⟨712, 713, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_9 :
    m9t08_06a_evBoxOk 10 ⟨713, 715, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_10 :
    m9t08_06a_evBoxOk 10 ⟨715, 717, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_11 :
    m9t08_06a_evBoxOk 10 ⟨717, 719, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_12 :
    m9t08_06a_evBoxOk 10 ⟨719, 721, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_13 :
    m9t08_06a_evBoxOk 10 ⟨721, 723, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_14 :
    m9t08_06a_evBoxOk 10 ⟨723, 725, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_15 :
    m9t08_06a_evBoxOk 10 ⟨725, 727, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_16 :
    m9t08_06a_evBoxOk 10 ⟨727, 729, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_17 :
    m9t08_06a_evBoxOk 10 ⟨729, 731, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_18 :
    m9t08_06a_evBoxOk 10 ⟨731, 733, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_19 :
    m9t08_06a_evBoxOk 10 ⟨733, 735, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_20 :
    m9t08_06a_evBoxOk 10 ⟨735, 737, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_21 :
    m9t08_06a_evBoxOk 10 ⟨737, 741, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_22 :
    m9t08_06a_evBoxOk 10 ⟨741, 745, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_23 :
    m9t08_06a_evBoxOk 10 ⟨745, 749, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_24 :
    m9t08_06a_evBoxOk 10 ⟨749, 753, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_25 :
    m9t08_06a_evBoxOk 10 ⟨753, 757, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_26 :
    m9t08_06a_evBoxOk 10 ⟨757, 761, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_27 :
    m9t08_06a_evBoxOk 10 ⟨761, 765, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_28 :
    m9t08_06a_evBoxOk 10 ⟨765, 769, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_29 :
    m9t08_06a_evBoxOk 10 ⟨769, 773, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_30 :
    m9t08_06a_evBoxOk 10 ⟨773, 777, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_31 :
    m9t08_06a_evBoxOk 10 ⟨777, 781, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_32 :
    m9t08_06a_evBoxOk 10 ⟨781, 785, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_33 :
    m9t08_06a_evBoxOk 10 ⟨785, 789, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_34 :
    m9t08_06a_evBoxOk 10 ⟨789, 793, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_35 :
    m9t08_06a_evBoxOk 10 ⟨793, 797, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_36 :
    m9t08_06a_evBoxOk 10 ⟨797, 801, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_37 :
    m9t08_06a_evBoxOk 10 ⟨801, 805, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_38 :
    m9t08_06a_evBoxOk 10 ⟨805, 809, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_39 :
    m9t08_06a_evBoxOk 10 ⟨809, 813, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_40 :
    m9t08_06a_evBoxOk 10 ⟨813, 817, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_41 :
    m9t08_06a_evBoxOk 10 ⟨817, 821, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_42 :
    m9t08_06a_evBoxOk 10 ⟨821, 825, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_43 :
    m9t08_06a_evBoxOk 10 ⟨825, 829, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_44 :
    m9t08_06a_evBoxOk 10 ⟨829, 833, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_45 :
    m9t08_06a_evBoxOk 10 ⟨833, 837, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_46 :
    m9t08_06a_evBoxOk 10 ⟨837, 841, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_47 :
    m9t08_06a_evBoxOk 10 ⟨841, 845, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_48 :
    m9t08_06a_evBoxOk 10 ⟨845, 849, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_49 :
    m9t08_06a_evBoxOk 10 ⟨849, 853, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_50 :
    m9t08_06a_evBoxOk 10 ⟨853, 857, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_51 :
    m9t08_06a_evBoxOk 10 ⟨857, 861, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_52 :
    m9t08_06a_evBoxOk 10 ⟨861, 865, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_53 :
    m9t08_06a_evBoxOk 10 ⟨865, 869, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_54 :
    m9t08_06a_evBoxOk 10 ⟨869, 877, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_55 :
    m9t08_06a_evBoxOk 10 ⟨877, 885, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_56 :
    m9t08_06a_evBoxOk 10 ⟨885, 893, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_57 :
    m9t08_06a_evBoxOk 10 ⟨893, 901, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_58 :
    m9t08_06a_evBoxOk 10 ⟨901, 909, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_59 :
    m9t08_06a_evBoxOk 10 ⟨909, 917, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_60 :
    m9t08_06a_evBoxOk 10 ⟨917, 925, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_61 :
    m9t08_06a_evBoxOk 10 ⟨925, 933, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_62 :
    m9t08_06a_evBoxOk 10 ⟨933, 941, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_63 :
    m9t08_06a_evBoxOk 10 ⟨941, 949, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_64 :
    m9t08_06a_evBoxOk 10 ⟨949, 957, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_65 :
    m9t08_06a_evBoxOk 10 ⟨957, 965, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_66 :
    m9t08_06a_evBoxOk 10 ⟨965, 973, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_67 :
    m9t08_06a_evBoxOk 10 ⟨973, 981, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_68 :
    m9t08_06a_evBoxOk 10 ⟨981, 989, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_69 :
    m9t08_06a_evBoxOk 10 ⟨989, 997, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_70 :
    m9t08_06a_evBoxOk 10 ⟨997, 1005, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_71 :
    m9t08_06a_evBoxOk 10 ⟨1005, 1013, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_72 :
    m9t08_06a_evBoxOk 10 ⟨1013, 1021, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_73 :
    m9t08_06a_evBoxOk 10 ⟨1021, 1029, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_74 :
    m9t08_06a_evBoxOk 10 ⟨1029, 1045, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_75 :
    m9t08_06a_evBoxOk 10 ⟨1045, 1061, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_76 :
    m9t08_06a_evBoxOk 10 ⟨1061, 1077, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_77 :
    m9t08_06a_evBoxOk 10 ⟨1077, 1093, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_78 :
    m9t08_06a_evBoxOk 10 ⟨1093, 1109, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_79 :
    m9t08_06a_evBoxOk 10 ⟨1109, 1125, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_80 :
    m9t08_06a_evBoxOk 10 ⟨1125, 1141, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_81 :
    m9t08_06a_evBoxOk 10 ⟨1141, 1157, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_82 :
    m9t08_06a_evBoxOk 10 ⟨1157, 1173, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_83 :
    m9t08_06a_evBoxOk 10 ⟨1173, 1189, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_84 :
    m9t08_06a_evBoxOk 10 ⟨1189, 1205, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_85 :
    m9t08_06a_evBoxOk 10 ⟨1205, 1221, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_86 :
    m9t08_06a_evBoxOk 10 ⟨1221, 1237, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_87 :
    m9t08_06a_evBoxOk 10 ⟨1237, 1253, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_88 :
    m9t08_06a_evBoxOk 10 ⟨1253, 1269, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_89 :
    m9t08_06a_evBoxOk 10 ⟨1269, 1285, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_90 :
    m9t08_06a_evBoxOk 10 ⟨1285, 1301, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_91 :
    m9t08_06a_evBoxOk 10 ⟨1301, 1317, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_92 :
    m9t08_06a_evBoxOk 10 ⟨1317, 1349, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_93 :
    m9t08_06a_evBoxOk 10 ⟨1349, 1381, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_94 :
    m9t08_06a_evBoxOk 10 ⟨1381, 1413, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_95 :
    m9t08_06a_evBoxOk 10 ⟨1413, 1445, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_96 :
    m9t08_06a_evBoxOk 10 ⟨1445, 1477, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_97 :
    m9t08_06a_evBoxOk 10 ⟨1477, 1509, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_98 :
    m9t08_06a_evBoxOk 10 ⟨1509, 1541, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_99 :
    m9t08_06a_evBoxOk 10 ⟨1541, 1573, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_100 :
    m9t08_06a_evBoxOk 10 ⟨1573, 1605, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_101 :
    m9t08_06a_evBoxOk 10 ⟨1605, 1637, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_102 :
    m9t08_06a_evBoxOk 10 ⟨1637, 1669, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_103 :
    m9t08_06a_evBoxOk 10 ⟨1669, 1701, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_104 :
    m9t08_06a_evBoxOk 10 ⟨1701, 1733, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_105 :
    m9t08_06a_evBoxOk 10 ⟨1733, 1765, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_106 :
    m9t08_06a_evBoxOk 10 ⟨1765, 1797, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_107 :
    m9t08_06a_evBoxOk 10 ⟨1797, 1829, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_108 :
    m9t08_06a_evBoxOk 10 ⟨1829, 1861, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_109 :
    m9t08_06a_evBoxOk 10 ⟨1861, 1925, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_110 :
    m9t08_06a_evBoxOk 10 ⟨1925, 1989, 64, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_111 :
    m9t08_06a_evBoxOk 10 ⟨1989, 2053, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_112 :
    m9t08_06a_evBoxOk 10 ⟨2053, 2117, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_113 :
    m9t08_06a_evBoxOk 10 ⟨2117, 2181, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_114 :
    m9t08_06a_evBoxOk 10 ⟨2181, 2245, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_115 :
    m9t08_06a_evBoxOk 10 ⟨2245, 2309, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_116 :
    m9t08_06a_evBoxOk 10 ⟨2309, 2373, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_117 :
    m9t08_06a_evBoxOk 10 ⟨2373, 2437, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_118 :
    m9t08_06a_evBoxOk 10 ⟨2437, 2501, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_119 :
    m9t08_06a_evBoxOk 10 ⟨2501, 2565, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_120 :
    m9t08_06a_evBoxOk 10 ⟨2565, 2629, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_121 :
    m9t08_06a_evBoxOk 10 ⟨2629, 2693, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_122 :
    m9t08_06a_evBoxOk 10 ⟨2693, 2757, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_123 :
    m9t08_06a_evBoxOk 10 ⟨2757, 2821, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_124 :
    m9t08_06a_evBoxOk 10 ⟨2821, 2885, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_125 :
    m9t08_06a_evBoxOk 10 ⟨2885, 2949, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_126 :
    m9t08_06a_evBoxOk 10 ⟨2949, 3077, 64, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_127 :
    m9t08_06a_evBoxOk 10 ⟨3077, 3205, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_128 :
    m9t08_06a_evBoxOk 10 ⟨3205, 3333, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_129 :
    m9t08_06a_evBoxOk 10 ⟨3333, 3461, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_130 :
    m9t08_06a_evBoxOk 10 ⟨3461, 3589, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_131 :
    m9t08_06a_evBoxOk 10 ⟨7178, 7429, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_132 :
    m9t08_06a_evBoxOk 10 ⟨7429, 7680, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08_06a_ev10_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      10 60 1
      917 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      10 60 1
      11 1 (m9t08_06a_ev10_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_59 <|
  hr
private theorem m9t08_06a_ev10_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      10 60 1
      2565 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      10 60 1
      917 64 (m9t08_06a_ev10_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_119 <|
  hr
private theorem m9t08_06a_ev10_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      10 60 1
      2565 64 m9t08_06a_ev10_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_06a_ev10_132 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t08_06a_ev10_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06a_m11 m9t08_06a_m12 m9t08_06a_m22
      m9t08_06a_m11Col m9t08_06a_m12Col m9t08_06a_m22Col
      m9t08_06a_hsI m9t08_06a_hσI m9t08_06a_heI
      10 60 1
      11 1 m9t08_06a_ev10_boxes = true :=
  m9t08_06a_ev10_ok_s0 <|
  m9t08_06a_ev10_ok_s1 <|
  m9t08_06a_ev10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
