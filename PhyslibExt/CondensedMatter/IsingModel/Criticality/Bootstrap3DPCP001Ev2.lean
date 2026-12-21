/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP001Core

/-!
# Parent Even Continuum Chunk 2 for `[103/200,517/1000]x[32/25,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp001_ev4_s0_0 :
    pcp001_evBoxOk 4
      ⟨321, 322, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_1 :
    pcp001_evBoxOk 4
      ⟨322, 323, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_2 :
    pcp001_evBoxOk 4
      ⟨323, 324, 64, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_3 :
    pcp001_evBoxOk 4
      ⟨324, 325, 64, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_4 :
    pcp001_evBoxOk 4
      ⟨650, 651, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_5 :
    pcp001_evBoxOk 4
      ⟨651, 652, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_6 :
    pcp001_evBoxOk 4
      ⟨652, 653, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_7 :
    pcp001_evBoxOk 4
      ⟨653, 654, 128, 22, 8, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_8 :
    pcp001_evBoxOk 4
      ⟨654, 655, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_9 :
    pcp001_evBoxOk 4
      ⟨655, 656, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_10 :
    pcp001_evBoxOk 4
      ⟨656, 657, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_11 :
    pcp001_evBoxOk 4
      ⟨1314, 1315, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_12 :
    pcp001_evBoxOk 4
      ⟨1315, 1316, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_13 :
    pcp001_evBoxOk 4
      ⟨1316, 1317, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_14 :
    pcp001_evBoxOk 4
      ⟨1317, 1318, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_15 :
    pcp001_evBoxOk 4
      ⟨1318, 1319, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_16 :
    pcp001_evBoxOk 4
      ⟨1319, 1320, 256, 26, 8, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_17 :
    pcp001_evBoxOk 4
      ⟨1320, 1321, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_18 :
    pcp001_evBoxOk 4
      ⟨1321, 1322, 256, 26, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_19 :
    pcp001_evBoxOk 4
      ⟨661, 662, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_20 :
    pcp001_evBoxOk 4
      ⟨662, 663, 128, 22, 8, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_21 :
    pcp001_evBoxOk 4
      ⟨663, 664, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_22 :
    pcp001_evBoxOk 4
      ⟨664, 665, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_23 :
    pcp001_evBoxOk 4
      ⟨665, 666, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_24 :
    pcp001_evBoxOk 4
      ⟨666, 667, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_25 :
    pcp001_evBoxOk 4
      ⟨667, 668, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_26 :
    pcp001_evBoxOk 4
      ⟨668, 669, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_27 :
    pcp001_evBoxOk 4
      ⟨669, 671, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_28 :
    pcp001_evBoxOk 4
      ⟨671, 673, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_29 :
    pcp001_evBoxOk 4
      ⟨673, 675, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_30 :
    pcp001_evBoxOk 4
      ⟨675, 677, 128, 22, 7, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_31 :
    pcp001_evBoxOk 4
      ⟨677, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_32 :
    pcp001_evBoxOk 4
      ⟨679, 681, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_33 :
    pcp001_evBoxOk 4
      ⟨681, 683, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_34 :
    pcp001_evBoxOk 4
      ⟨683, 685, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_35 :
    pcp001_evBoxOk 4
      ⟨685, 687, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_36 :
    pcp001_evBoxOk 4
      ⟨687, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_37 :
    pcp001_evBoxOk 4
      ⟨689, 693, 128, 22, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_38 :
    pcp001_evBoxOk 4
      ⟨693, 697, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_39 :
    pcp001_evBoxOk 4
      ⟨697, 701, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_40 :
    pcp001_evBoxOk 4
      ⟨701, 705, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_41 :
    pcp001_evBoxOk 4
      ⟨705, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_42 :
    pcp001_evBoxOk 4
      ⟨709, 713, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_43 :
    pcp001_evBoxOk 4
      ⟨713, 717, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_44 :
    pcp001_evBoxOk 4
      ⟨717, 721, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_45 :
    pcp001_evBoxOk 4
      ⟨721, 725, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_46 :
    pcp001_evBoxOk 4
      ⟨725, 729, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_47 :
    pcp001_evBoxOk 4
      ⟨729, 733, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_48 :
    pcp001_evBoxOk 4
      ⟨733, 737, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_49 :
    pcp001_evBoxOk 4
      ⟨737, 741, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_50 :
    pcp001_evBoxOk 4
      ⟨741, 745, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_51 :
    pcp001_evBoxOk 4
      ⟨745, 749, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_52 :
    pcp001_evBoxOk 4
      ⟨749, 753, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_53 :
    pcp001_evBoxOk 4
      ⟨753, 757, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_54 :
    pcp001_evBoxOk 4
      ⟨757, 761, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_55 :
    pcp001_evBoxOk 4
      ⟨761, 765, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_56 :
    pcp001_evBoxOk 4
      ⟨765, 769, 128, 22, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_57 :
    pcp001_evBoxOk 4
      ⟨769, 773, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_58 :
    pcp001_evBoxOk 4
      ⟨773, 777, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_59 :
    pcp001_evBoxOk 4
      ⟨777, 781, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_60 :
    pcp001_evBoxOk 4
      ⟨781, 785, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_61 :
    pcp001_evBoxOk 4
      ⟨785, 789, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_62 :
    pcp001_evBoxOk 4
      ⟨789, 793, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_63 :
    pcp001_evBoxOk 4
      ⟨793, 797, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_64 :
    pcp001_evBoxOk 4
      ⟨797, 801, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_65 :
    pcp001_evBoxOk 4
      ⟨801, 805, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_66 :
    pcp001_evBoxOk 4
      ⟨805, 809, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_67 :
    pcp001_evBoxOk 4
      ⟨809, 813, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_68 :
    pcp001_evBoxOk 4
      ⟨813, 817, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_69 :
    pcp001_evBoxOk 4
      ⟨817, 821, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_70 :
    pcp001_evBoxOk 4
      ⟨821, 825, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_71 :
    pcp001_evBoxOk 4
      ⟨825, 829, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_72 :
    pcp001_evBoxOk 4
      ⟨829, 833, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_73 :
    pcp001_evBoxOk 4
      ⟨833, 837, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_74 :
    pcp001_evBoxOk 4
      ⟨837, 841, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_75 :
    pcp001_evBoxOk 4
      ⟨841, 845, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_76 :
    pcp001_evBoxOk 4
      ⟨845, 849, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_77 :
    pcp001_evBoxOk 4
      ⟨849, 853, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_78 :
    pcp001_evBoxOk 4
      ⟨853, 857, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_79 :
    pcp001_evBoxOk 4
      ⟨857, 861, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_80 :
    pcp001_evBoxOk 4
      ⟨861, 865, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_81 :
    pcp001_evBoxOk 4
      ⟨865, 869, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_82 :
    pcp001_evBoxOk 4
      ⟨869, 873, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_83 :
    pcp001_evBoxOk 4
      ⟨873, 877, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_84 :
    pcp001_evBoxOk 4
      ⟨877, 881, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_85 :
    pcp001_evBoxOk 4
      ⟨881, 885, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_86 :
    pcp001_evBoxOk 4
      ⟨885, 889, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_87 :
    pcp001_evBoxOk 4
      ⟨889, 893, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_88 :
    pcp001_evBoxOk 4
      ⟨893, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_89 :
    pcp001_evBoxOk 4
      ⟨897, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_90 :
    pcp001_evBoxOk 4
      ⟨901, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_91 :
    pcp001_evBoxOk 4
      ⟨905, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_92 :
    pcp001_evBoxOk 4
      ⟨909, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_93 :
    pcp001_evBoxOk 4
      ⟨913, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_94 :
    pcp001_evBoxOk 4
      ⟨917, 921, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_95 :
    pcp001_evBoxOk 4
      ⟨921, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_96 :
    pcp001_evBoxOk 4
      ⟨925, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_97 :
    pcp001_evBoxOk 4
      ⟨929, 933, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_98 :
    pcp001_evBoxOk 4
      ⟨933, 937, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_99 :
    pcp001_evBoxOk 4
      ⟨937, 941, 128, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_100 :
    pcp001_evBoxOk 4
      ⟨941, 945, 128, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_101 :
    pcp001_evBoxOk 4
      ⟨945, 949, 128, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_102 :
    pcp001_evBoxOk 4
      ⟨949, 953, 128, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_103 :
    pcp001_evBoxOk 4
      ⟨953, 957, 128, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_104 :
    pcp001_evBoxOk 4
      ⟨957, 961, 128, 21, 6, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_105 :
    pcp001_evBoxOk 4
      ⟨961, 965, 128, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_106 :
    pcp001_evBoxOk 4
      ⟨965, 969, 128, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_107 :
    pcp001_evBoxOk 4
      ⟨969, 973, 128, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_108 :
    pcp001_evBoxOk 4
      ⟨973, 977, 128, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_109 :
    pcp001_evBoxOk 4
      ⟨977, 981, 128, 21, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_110 :
    pcp001_evBoxOk 4
      ⟨981, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_111 :
    pcp001_evBoxOk 4
      ⟨983, 985, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_112 :
    pcp001_evBoxOk 4
      ⟨985, 987, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_113 :
    pcp001_evBoxOk 4
      ⟨987, 989, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_114 :
    pcp001_evBoxOk 4
      ⟨989, 991, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_115 :
    pcp001_evBoxOk 4
      ⟨991, 993, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_116 :
    pcp001_evBoxOk 4
      ⟨993, 995, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_117 :
    pcp001_evBoxOk 4
      ⟨995, 997, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_118 :
    pcp001_evBoxOk 4
      ⟨997, 999, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_119 :
    pcp001_evBoxOk 4
      ⟨999, 1001, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_120 :
    pcp001_evBoxOk 4
      ⟨1001, 1003, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_121 :
    pcp001_evBoxOk 4
      ⟨1003, 1005, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_122 :
    pcp001_evBoxOk 4
      ⟨1005, 1007, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_123 :
    pcp001_evBoxOk 4
      ⟨1007, 1009, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_124 :
    pcp001_evBoxOk 4
      ⟨1009, 1011, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_125 :
    pcp001_evBoxOk 4
      ⟨1011, 1013, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_126 :
    pcp001_evBoxOk 4
      ⟨1013, 1015, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_127 :
    pcp001_evBoxOk 4
      ⟨1015, 1017, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_128 :
    pcp001_evBoxOk 4
      ⟨1017, 1019, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_129 :
    pcp001_evBoxOk 4
      ⟨1019, 1021, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_130 :
    pcp001_evBoxOk 4
      ⟨1021, 1023, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_131 :
    pcp001_evBoxOk 4
      ⟨1023, 1025, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_132 :
    pcp001_evBoxOk 4
      ⟨1025, 1027, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_133 :
    pcp001_evBoxOk 4
      ⟨1027, 1029, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_134 :
    pcp001_evBoxOk 4
      ⟨1029, 1031, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_135 :
    pcp001_evBoxOk 4
      ⟨1031, 1033, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_136 :
    pcp001_evBoxOk 4
      ⟨1033, 1035, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_137 :
    pcp001_evBoxOk 4
      ⟨1035, 1037, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_138 :
    pcp001_evBoxOk 4
      ⟨1037, 1039, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_139 :
    pcp001_evBoxOk 4
      ⟨1039, 1041, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_140 :
    pcp001_evBoxOk 4
      ⟨1041, 1043, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_141 :
    pcp001_evBoxOk 4
      ⟨1043, 1047, 128, 20, 8, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_142 :
    pcp001_evBoxOk 4
      ⟨1047, 1051, 128, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_143 :
    pcp001_evBoxOk 4
      ⟨1051, 1055, 128, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_144 :
    pcp001_evBoxOk 4
      ⟨1055, 1059, 128, 20, 7, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_145 :
    pcp001_evBoxOk 4
      ⟨1059, 1063, 128, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_146 :
    pcp001_evBoxOk 4
      ⟨1063, 1067, 128, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_147 :
    pcp001_evBoxOk 4
      ⟨1067, 1071, 128, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_148 :
    pcp001_evBoxOk 4
      ⟨1071, 1075, 128, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_149 :
    pcp001_evBoxOk 4
      ⟨1075, 1079, 128, 20, 6, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_150 :
    pcp001_evBoxOk 4
      ⟨1079, 1083, 128, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_151 :
    pcp001_evBoxOk 4
      ⟨1083, 1087, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_152 :
    pcp001_evBoxOk 4
      ⟨1087, 1091, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_153 :
    pcp001_evBoxOk 4
      ⟨1091, 1095, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_154 :
    pcp001_evBoxOk 4
      ⟨1095, 1099, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_155 :
    pcp001_evBoxOk 4
      ⟨1099, 1103, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_156 :
    pcp001_evBoxOk 4
      ⟨1103, 1107, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_157 :
    pcp001_evBoxOk 4
      ⟨1107, 1111, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_158 :
    pcp001_evBoxOk 4
      ⟨1111, 1115, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_159 :
    pcp001_evBoxOk 4
      ⟨1115, 1119, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_160 :
    pcp001_evBoxOk 4
      ⟨1119, 1123, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_161 :
    pcp001_evBoxOk 4
      ⟨1123, 1127, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_162 :
    pcp001_evBoxOk 4
      ⟨1127, 1131, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_163 :
    pcp001_evBoxOk 4
      ⟨1131, 1135, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_164 :
    pcp001_evBoxOk 4
      ⟨1135, 1139, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_165 :
    pcp001_evBoxOk 4
      ⟨1139, 1143, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_166 :
    pcp001_evBoxOk 4
      ⟨1143, 1147, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_167 :
    pcp001_evBoxOk 4
      ⟨1147, 1151, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_168 :
    pcp001_evBoxOk 4
      ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_169 :
    pcp001_evBoxOk 4
      ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_170 :
    pcp001_evBoxOk 4
      ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_171 :
    pcp001_evBoxOk 4
      ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_172 :
    pcp001_evBoxOk 4
      ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_173 :
    pcp001_evBoxOk 4
      ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_174 :
    pcp001_evBoxOk 4
      ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_175 :
    pcp001_evBoxOk 4
      ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_176 :
    pcp001_evBoxOk 4
      ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_177 :
    pcp001_evBoxOk 4
      ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_178 :
    pcp001_evBoxOk 4
      ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_179 :
    pcp001_evBoxOk 4
      ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_180 :
    pcp001_evBoxOk 4
      ⟨1199, 1203, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_181 :
    pcp001_evBoxOk 4
      ⟨1203, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_182 :
    pcp001_evBoxOk 4
      ⟨1207, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_183 :
    pcp001_evBoxOk 4
      ⟨1211, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_184 :
    pcp001_evBoxOk 4
      ⟨1215, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_185 :
    pcp001_evBoxOk 4
      ⟨1219, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_186 :
    pcp001_evBoxOk 4
      ⟨1223, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_187 :
    pcp001_evBoxOk 4
      ⟨1227, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_188 :
    pcp001_evBoxOk 4
      ⟨1231, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_189 :
    pcp001_evBoxOk 4
      ⟨1235, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_190 :
    pcp001_evBoxOk 4
      ⟨1239, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_191 :
    pcp001_evBoxOk 4
      ⟨1243, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_192 :
    pcp001_evBoxOk 4
      ⟨1247, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_193 :
    pcp001_evBoxOk 4
      ⟨1251, 1255, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_194 :
    pcp001_evBoxOk 4
      ⟨1255, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_195 :
    pcp001_evBoxOk 4
      ⟨1259, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_196 :
    pcp001_evBoxOk 4
      ⟨1263, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_197 :
    pcp001_evBoxOk 4
      ⟨1267, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_198 :
    pcp001_evBoxOk 4
      ⟨1271, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_199 :
    pcp001_evBoxOk 4
      ⟨1275, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_200 :
    pcp001_evBoxOk 4
      ⟨1279, 1283, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_201 :
    pcp001_evBoxOk 4
      ⟨1283, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_202 :
    pcp001_evBoxOk 4
      ⟨1287, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_203 :
    pcp001_evBoxOk 4
      ⟨1291, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_204 :
    pcp001_evBoxOk 4
      ⟨1295, 1303, 128, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_205 :
    pcp001_evBoxOk 4
      ⟨1303, 1311, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_206 :
    pcp001_evBoxOk 4
      ⟨1311, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_207 :
    pcp001_evBoxOk 4
      ⟨1319, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_208 :
    pcp001_evBoxOk 4
      ⟨1327, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_209 :
    pcp001_evBoxOk 4
      ⟨1335, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_210 :
    pcp001_evBoxOk 4
      ⟨1343, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_211 :
    pcp001_evBoxOk 4
      ⟨1351, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_212 :
    pcp001_evBoxOk 4
      ⟨1359, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_213 :
    pcp001_evBoxOk 4
      ⟨1367, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_214 :
    pcp001_evBoxOk 4
      ⟨1375, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_215 :
    pcp001_evBoxOk 4
      ⟨1383, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_216 :
    pcp001_evBoxOk 4
      ⟨1391, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_217 :
    pcp001_evBoxOk 4
      ⟨1399, 1407, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_218 :
    pcp001_evBoxOk 4
      ⟨1407, 1415, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_219 :
    pcp001_evBoxOk 4
      ⟨1415, 1423, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_220 :
    pcp001_evBoxOk 4
      ⟨1423, 1431, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_221 :
    pcp001_evBoxOk 4
      ⟨1431, 1439, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_222 :
    pcp001_evBoxOk 4
      ⟨1439, 1447, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_223 :
    pcp001_evBoxOk 4
      ⟨1447, 1455, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_224 :
    pcp001_evBoxOk 4
      ⟨1455, 1463, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_225 :
    pcp001_evBoxOk 4
      ⟨1463, 1471, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_226 :
    pcp001_evBoxOk 4
      ⟨1471, 1479, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_227 :
    pcp001_evBoxOk 4
      ⟨1479, 1487, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_228 :
    pcp001_evBoxOk 4
      ⟨1487, 1495, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_229 :
    pcp001_evBoxOk 4
      ⟨1495, 1503, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_230 :
    pcp001_evBoxOk 4
      ⟨1503, 1511, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_231 :
    pcp001_evBoxOk 4
      ⟨1511, 1519, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_232 :
    pcp001_evBoxOk 4
      ⟨1519, 1535, 128, 19, 6, 2⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_233 :
    pcp001_evBoxOk 4
      ⟨1535, 1551, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_234 :
    pcp001_evBoxOk 4
      ⟨1551, 1567, 128, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_235 :
    pcp001_evBoxOk 4
      ⟨1567, 1583, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_236 :
    pcp001_evBoxOk 4
      ⟨1583, 1599, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_237 :
    pcp001_evBoxOk 4
      ⟨1599, 1615, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_238 :
    pcp001_evBoxOk 4
      ⟨1615, 1631, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_239 :
    pcp001_evBoxOk 4
      ⟨1631, 1647, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_240 :
    pcp001_evBoxOk 4
      ⟨1647, 1663, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_241 :
    pcp001_evBoxOk 4
      ⟨1663, 1679, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_242 :
    pcp001_evBoxOk 4
      ⟨1679, 1695, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_243 :
    pcp001_evBoxOk 4
      ⟨1695, 1711, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_244 :
    pcp001_evBoxOk 4
      ⟨1711, 1727, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_245 :
    pcp001_evBoxOk 4
      ⟨1727, 1743, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_246 :
    pcp001_evBoxOk 4
      ⟨1743, 1759, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_247 :
    pcp001_evBoxOk 4
      ⟨1759, 1775, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_248 :
    pcp001_evBoxOk 4
      ⟨1775, 1791, 128, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_249 :
    pcp001_evBoxOk 4
      ⟨1791, 1807, 128, 18, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_250 :
    pcp001_evBoxOk 4
      ⟨1807, 1823, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_251 :
    pcp001_evBoxOk 4
      ⟨1823, 1839, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_252 :
    pcp001_evBoxOk 4
      ⟨1839, 1855, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_253 :
    pcp001_evBoxOk 4
      ⟨1855, 1871, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_254 :
    pcp001_evBoxOk 4
      ⟨1871, 1887, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_255 :
    pcp001_evBoxOk 4
      ⟨1887, 1919, 128, 17, 5, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_256 :
    pcp001_evBoxOk 4
      ⟨1919, 1951, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_257 :
    pcp001_evBoxOk 4
      ⟨1951, 1983, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_258 :
    pcp001_evBoxOk 4
      ⟨1983, 2015, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_259 :
    pcp001_evBoxOk 4
      ⟨2015, 2047, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_260 :
    pcp001_evBoxOk 4
      ⟨2047, 2079, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_261 :
    pcp001_evBoxOk 4
      ⟨2079, 2111, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_262 :
    pcp001_evBoxOk 4
      ⟨2111, 2143, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_263 :
    pcp001_evBoxOk 4
      ⟨2143, 2175, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_264 :
    pcp001_evBoxOk 4
      ⟨2175, 2207, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_265 :
    pcp001_evBoxOk 4
      ⟨2207, 2239, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_266 :
    pcp001_evBoxOk 4
      ⟨2239, 2271, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_267 :
    pcp001_evBoxOk 4
      ⟨2271, 2303, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_268 :
    pcp001_evBoxOk 4
      ⟨2303, 2335, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_269 :
    pcp001_evBoxOk 4
      ⟨2335, 2367, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_270 :
    pcp001_evBoxOk 4
      ⟨2367, 2399, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_271 :
    pcp001_evBoxOk 4
      ⟨2399, 2431, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_272 :
    pcp001_evBoxOk 4
      ⟨2431, 2463, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_273 :
    pcp001_evBoxOk 4
      ⟨2463, 2495, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_274 :
    pcp001_evBoxOk 4
      ⟨2495, 2527, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_275 :
    pcp001_evBoxOk 4
      ⟨2527, 2559, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_276 :
    pcp001_evBoxOk 4
      ⟨2559, 2623, 128, 15, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_277 :
    pcp001_evBoxOk 4
      ⟨2623, 2687, 128, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_278 :
    pcp001_evBoxOk 4
      ⟨2687, 2751, 128, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_279 :
    pcp001_evBoxOk 4
      ⟨2751, 2815, 128, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_280 :
    pcp001_evBoxOk 4
      ⟨2815, 2879, 128, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_281 :
    pcp001_evBoxOk 4
      ⟨2879, 2943, 128, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_282 :
    pcp001_evBoxOk 4
      ⟨2943, 3007, 128, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_283 :
    pcp001_evBoxOk 4
      ⟨3007, 3071, 128, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_284 :
    pcp001_evBoxOk 4
      ⟨3071, 3135, 128, 13, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_285 :
    pcp001_evBoxOk 4
      ⟨3135, 3199, 128, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_286 :
    pcp001_evBoxOk 4
      ⟨3199, 3263, 128, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_287 :
    pcp001_evBoxOk 4
      ⟨3263, 3327, 128, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_288 :
    pcp001_evBoxOk 4
      ⟨3327, 3391, 128, 12, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_289 :
    pcp001_evBoxOk 4
      ⟨3391, 3455, 128, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_290 :
    pcp001_evBoxOk 4
      ⟨3455, 3519, 128, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_291 :
    pcp001_evBoxOk 4
      ⟨3519, 3583, 128, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_292 :
    pcp001_evBoxOk 4
      ⟨3583, 3647, 128, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_293 :
    pcp001_evBoxOk 4
      ⟨3647, 3711, 128, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_294 :
    pcp001_evBoxOk 4
      ⟨3711, 3775, 128, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_295 :
    pcp001_evBoxOk 4
      ⟨3775, 3839, 128, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_296 :
    pcp001_evBoxOk 4
      ⟨3839, 3903, 128, 10, 2, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_297 :
    pcp001_evBoxOk 4
      ⟨3903, 4031, 128, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_298 :
    pcp001_evBoxOk 4
      ⟨4031, 4159, 128, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_299 :
    pcp001_evBoxOk 4
      ⟨4159, 4287, 128, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_300 :
    pcp001_evBoxOk 4
      ⟨4287, 4415, 128, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_301 :
    pcp001_evBoxOk 4
      ⟨4415, 4543, 128, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_302 :
    pcp001_evBoxOk 4
      ⟨4543, 4671, 128, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_303 :
    pcp001_evBoxOk 4
      ⟨4671, 4799, 128, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_304 :
    pcp001_evBoxOk 4
      ⟨4799, 4927, 128, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_305 :
    pcp001_evBoxOk 4
      ⟨4927, 5055, 128, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_306 :
    pcp001_evBoxOk 4
      ⟨5055, 5183, 128, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_307 :
    pcp001_evBoxOk 4
      ⟨5183, 5311, 128, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_308 :
    pcp001_evBoxOk 4
      ⟨5311, 5439, 128, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_309 :
    pcp001_evBoxOk 4
      ⟨5439, 5567, 128, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_310 :
    pcp001_evBoxOk 4
      ⟨5567, 5695, 128, 3, 2, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_311 :
    pcp001_evBoxOk 4
      ⟨5695, 5823, 128, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_312 :
    pcp001_evBoxOk 4
      ⟨5823, 5951, 128, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp001_ev4_s0_313 :
    pcp001_evBoxOk 4
      ⟨5951, 6144, 128, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp001_ev4_s0_boxes_c0 : List EvenFastBox :=
  [⟨321, 322, 64, 22, 7, 1⟩, ⟨322, 323, 64, 22, 7, 1⟩, ⟨323, 324, 64, 22, 7, 1⟩,
   ⟨324, 325, 64, 22, 7, 2⟩, ⟨650, 651, 128, 22, 7, 1⟩, ⟨651, 652, 128, 22, 7, 1⟩,
   ⟨652, 653, 128, 22, 7, 1⟩, ⟨653, 654, 128, 22, 8, 1⟩, ⟨654, 655, 128, 22, 7, 2⟩,
   ⟨655, 656, 128, 22, 8, 2⟩, ⟨656, 657, 128, 22, 8, 2⟩, ⟨1314, 1315, 256, 26, 7, 2⟩,
   ⟨1315, 1316, 256, 26, 8, 2⟩, ⟨1316, 1317, 256, 26, 8, 2⟩, ⟨1317, 1318, 256, 26, 8, 2⟩,
   ⟨1318, 1319, 256, 26, 8, 2⟩, ⟨1319, 1320, 256, 26, 8, 2⟩, ⟨1320, 1321, 256, 26, 7, 2⟩,
   ⟨1321, 1322, 256, 26, 7, 2⟩, ⟨661, 662, 128, 22, 8, 2⟩, ⟨662, 663, 128, 22, 8, 2⟩,
   ⟨663, 664, 128, 22, 7, 2⟩, ⟨664, 665, 128, 22, 7, 2⟩, ⟨665, 666, 128, 22, 7, 2⟩,
   ⟨666, 667, 128, 22, 7, 1⟩, ⟨667, 668, 128, 22, 7, 1⟩, ⟨668, 669, 128, 22, 7, 1⟩,
   ⟨669, 671, 128, 22, 7, 2⟩, ⟨671, 673, 128, 22, 7, 2⟩, ⟨673, 675, 128, 22, 7, 1⟩,
   ⟨675, 677, 128, 22, 7, 1⟩, ⟨677, 679, 128, 22, 6, 1⟩, ⟨679, 681, 128, 22, 6, 1⟩,
   ⟨681, 683, 128, 22, 6, 1⟩, ⟨683, 685, 128, 22, 6, 1⟩, ⟨685, 687, 128, 22, 6, 1⟩,
   ⟨687, 689, 128, 22, 6, 1⟩, ⟨689, 693, 128, 22, 7, 2⟩, ⟨693, 697, 128, 22, 6, 1⟩,
   ⟨697, 701, 128, 22, 6, 1⟩, ⟨701, 705, 128, 22, 6, 1⟩, ⟨705, 709, 128, 22, 6, 1⟩,
   ⟨709, 713, 128, 22, 6, 1⟩, ⟨713, 717, 128, 22, 6, 1⟩, ⟨717, 721, 128, 22, 6, 1⟩,
   ⟨721, 725, 128, 22, 6, 1⟩, ⟨725, 729, 128, 22, 6, 1⟩, ⟨729, 733, 128, 22, 6, 1⟩,
   ⟨733, 737, 128, 22, 6, 1⟩, ⟨737, 741, 128, 22, 6, 1⟩, ⟨741, 745, 128, 22, 6, 1⟩,
   ⟨745, 749, 128, 22, 6, 1⟩, ⟨749, 753, 128, 22, 6, 1⟩, ⟨753, 757, 128, 22, 6, 1⟩,
   ⟨757, 761, 128, 22, 6, 1⟩, ⟨761, 765, 128, 22, 6, 1⟩, ⟨765, 769, 128, 22, 6, 1⟩,
   ⟨769, 773, 128, 21, 6, 1⟩, ⟨773, 777, 128, 21, 6, 1⟩, ⟨777, 781, 128, 21, 6, 1⟩]
def pcp001_ev4_s0_boxes_c1 : List EvenFastBox :=
  [⟨781, 785, 128, 21, 6, 1⟩, ⟨785, 789, 128, 21, 6, 1⟩, ⟨789, 793, 128, 21, 6, 1⟩,
   ⟨793, 797, 128, 21, 6, 1⟩, ⟨797, 801, 128, 21, 6, 1⟩, ⟨801, 805, 128, 21, 6, 1⟩,
   ⟨805, 809, 128, 21, 6, 1⟩, ⟨809, 813, 128, 21, 6, 1⟩, ⟨813, 817, 128, 21, 6, 1⟩,
   ⟨817, 821, 128, 21, 6, 1⟩, ⟨821, 825, 128, 21, 6, 1⟩, ⟨825, 829, 128, 21, 6, 1⟩,
   ⟨829, 833, 128, 21, 6, 1⟩, ⟨833, 837, 128, 21, 6, 1⟩, ⟨837, 841, 128, 21, 6, 1⟩,
   ⟨841, 845, 128, 21, 6, 1⟩, ⟨845, 849, 128, 21, 6, 1⟩, ⟨849, 853, 128, 21, 6, 1⟩,
   ⟨853, 857, 128, 21, 6, 1⟩, ⟨857, 861, 128, 21, 6, 1⟩, ⟨861, 865, 128, 21, 6, 1⟩,
   ⟨865, 869, 128, 21, 6, 1⟩, ⟨869, 873, 128, 21, 6, 1⟩, ⟨873, 877, 128, 21, 6, 1⟩,
   ⟨877, 881, 128, 21, 6, 1⟩, ⟨881, 885, 128, 21, 6, 1⟩, ⟨885, 889, 128, 21, 6, 1⟩,
   ⟨889, 893, 128, 21, 6, 1⟩, ⟨893, 897, 128, 21, 6, 1⟩, ⟨897, 901, 128, 21, 6, 1⟩,
   ⟨901, 905, 128, 21, 6, 1⟩, ⟨905, 909, 128, 21, 6, 1⟩, ⟨909, 913, 128, 21, 6, 1⟩,
   ⟨913, 917, 128, 21, 6, 1⟩, ⟨917, 921, 128, 21, 6, 1⟩, ⟨921, 925, 128, 21, 6, 1⟩,
   ⟨925, 929, 128, 21, 6, 1⟩, ⟨929, 933, 128, 21, 6, 1⟩, ⟨933, 937, 128, 21, 6, 1⟩,
   ⟨937, 941, 128, 21, 7, 1⟩, ⟨941, 945, 128, 21, 7, 1⟩, ⟨945, 949, 128, 21, 6, 2⟩,
   ⟨949, 953, 128, 21, 6, 2⟩, ⟨953, 957, 128, 21, 6, 2⟩, ⟨957, 961, 128, 21, 6, 2⟩,
   ⟨961, 965, 128, 21, 7, 2⟩, ⟨965, 969, 128, 21, 7, 2⟩, ⟨969, 973, 128, 21, 7, 2⟩,
   ⟨973, 977, 128, 21, 7, 2⟩, ⟨977, 981, 128, 21, 7, 2⟩, ⟨981, 983, 128, 21, 6, 1⟩,
   ⟨983, 985, 128, 21, 6, 1⟩, ⟨985, 987, 128, 21, 6, 1⟩, ⟨987, 989, 128, 21, 6, 1⟩,
   ⟨989, 991, 128, 21, 6, 1⟩, ⟨991, 993, 128, 21, 6, 1⟩, ⟨993, 995, 128, 21, 6, 1⟩,
   ⟨995, 997, 128, 21, 6, 1⟩, ⟨997, 999, 128, 21, 6, 1⟩, ⟨999, 1001, 128, 21, 6, 1⟩]
def pcp001_ev4_s0_boxes_c2 : List EvenFastBox :=
  [⟨1001, 1003, 128, 21, 6, 1⟩, ⟨1003, 1005, 128, 21, 6, 1⟩, ⟨1005, 1007, 128, 21, 6, 1⟩,
   ⟨1007, 1009, 128, 21, 6, 1⟩, ⟨1009, 1011, 128, 21, 6, 1⟩, ⟨1011, 1013, 128, 21, 6, 1⟩,
   ⟨1013, 1015, 128, 21, 6, 1⟩, ⟨1015, 1017, 128, 21, 6, 1⟩, ⟨1017, 1019, 128, 21, 6, 1⟩,
   ⟨1019, 1021, 128, 21, 6, 1⟩, ⟨1021, 1023, 128, 21, 6, 1⟩, ⟨1023, 1025, 128, 21, 6, 1⟩,
   ⟨1025, 1027, 128, 20, 6, 1⟩, ⟨1027, 1029, 128, 20, 6, 1⟩, ⟨1029, 1031, 128, 20, 6, 1⟩,
   ⟨1031, 1033, 128, 20, 6, 1⟩, ⟨1033, 1035, 128, 20, 6, 1⟩, ⟨1035, 1037, 128, 20, 6, 1⟩,
   ⟨1037, 1039, 128, 20, 6, 1⟩, ⟨1039, 1041, 128, 20, 6, 1⟩, ⟨1041, 1043, 128, 20, 6, 1⟩,
   ⟨1043, 1047, 128, 20, 8, 2⟩, ⟨1047, 1051, 128, 20, 7, 2⟩, ⟨1051, 1055, 128, 20, 7, 2⟩,
   ⟨1055, 1059, 128, 20, 7, 2⟩, ⟨1059, 1063, 128, 20, 6, 2⟩, ⟨1063, 1067, 128, 20, 6, 2⟩,
   ⟨1067, 1071, 128, 20, 6, 2⟩, ⟨1071, 1075, 128, 20, 6, 2⟩, ⟨1075, 1079, 128, 20, 6, 2⟩,
   ⟨1079, 1083, 128, 20, 7, 1⟩, ⟨1083, 1087, 128, 20, 6, 1⟩, ⟨1087, 1091, 128, 20, 6, 1⟩,
   ⟨1091, 1095, 128, 20, 6, 1⟩, ⟨1095, 1099, 128, 20, 6, 1⟩, ⟨1099, 1103, 128, 20, 6, 1⟩,
   ⟨1103, 1107, 128, 20, 6, 1⟩, ⟨1107, 1111, 128, 20, 6, 1⟩, ⟨1111, 1115, 128, 20, 6, 1⟩,
   ⟨1115, 1119, 128, 20, 6, 1⟩, ⟨1119, 1123, 128, 20, 6, 1⟩, ⟨1123, 1127, 128, 20, 6, 1⟩,
   ⟨1127, 1131, 128, 20, 6, 1⟩, ⟨1131, 1135, 128, 20, 6, 1⟩, ⟨1135, 1139, 128, 20, 6, 1⟩,
   ⟨1139, 1143, 128, 20, 6, 1⟩, ⟨1143, 1147, 128, 20, 6, 1⟩, ⟨1147, 1151, 128, 20, 6, 1⟩,
   ⟨1151, 1155, 128, 20, 5, 1⟩, ⟨1155, 1159, 128, 20, 5, 1⟩, ⟨1159, 1163, 128, 20, 5, 1⟩,
   ⟨1163, 1167, 128, 20, 5, 1⟩, ⟨1167, 1171, 128, 20, 5, 1⟩, ⟨1171, 1175, 128, 20, 5, 1⟩,
   ⟨1175, 1179, 128, 20, 5, 1⟩, ⟨1179, 1183, 128, 20, 5, 1⟩, ⟨1183, 1187, 128, 20, 5, 1⟩,
   ⟨1187, 1191, 128, 20, 5, 1⟩, ⟨1191, 1195, 128, 20, 5, 1⟩, ⟨1195, 1199, 128, 20, 5, 1⟩]
def pcp001_ev4_s0_boxes_c3 : List EvenFastBox :=
  [⟨1199, 1203, 128, 20, 5, 1⟩, ⟨1203, 1207, 128, 20, 5, 1⟩, ⟨1207, 1211, 128, 20, 5, 1⟩,
   ⟨1211, 1215, 128, 20, 5, 1⟩, ⟨1215, 1219, 128, 20, 5, 1⟩, ⟨1219, 1223, 128, 20, 5, 1⟩,
   ⟨1223, 1227, 128, 20, 5, 1⟩, ⟨1227, 1231, 128, 20, 5, 1⟩, ⟨1231, 1235, 128, 20, 5, 1⟩,
   ⟨1235, 1239, 128, 20, 5, 1⟩, ⟨1239, 1243, 128, 20, 5, 1⟩, ⟨1243, 1247, 128, 20, 5, 1⟩,
   ⟨1247, 1251, 128, 20, 5, 1⟩, ⟨1251, 1255, 128, 20, 5, 1⟩, ⟨1255, 1259, 128, 20, 5, 1⟩,
   ⟨1259, 1263, 128, 20, 5, 1⟩, ⟨1263, 1267, 128, 20, 5, 1⟩, ⟨1267, 1271, 128, 20, 5, 1⟩,
   ⟨1271, 1275, 128, 20, 5, 1⟩, ⟨1275, 1279, 128, 20, 5, 1⟩, ⟨1279, 1283, 128, 20, 5, 1⟩,
   ⟨1283, 1287, 128, 19, 5, 1⟩, ⟨1287, 1291, 128, 19, 5, 1⟩, ⟨1291, 1295, 128, 19, 5, 1⟩,
   ⟨1295, 1303, 128, 19, 6, 2⟩, ⟨1303, 1311, 128, 19, 6, 1⟩, ⟨1311, 1319, 128, 19, 5, 1⟩,
   ⟨1319, 1327, 128, 19, 5, 1⟩, ⟨1327, 1335, 128, 19, 5, 1⟩, ⟨1335, 1343, 128, 19, 5, 1⟩,
   ⟨1343, 1351, 128, 19, 5, 1⟩, ⟨1351, 1359, 128, 19, 5, 1⟩, ⟨1359, 1367, 128, 19, 5, 1⟩,
   ⟨1367, 1375, 128, 19, 5, 1⟩, ⟨1375, 1383, 128, 19, 5, 1⟩, ⟨1383, 1391, 128, 19, 5, 1⟩,
   ⟨1391, 1399, 128, 19, 5, 1⟩, ⟨1399, 1407, 128, 19, 4, 1⟩, ⟨1407, 1415, 128, 19, 4, 1⟩,
   ⟨1415, 1423, 128, 19, 4, 1⟩, ⟨1423, 1431, 128, 19, 4, 1⟩, ⟨1431, 1439, 128, 19, 4, 1⟩,
   ⟨1439, 1447, 128, 19, 4, 1⟩, ⟨1447, 1455, 128, 19, 4, 1⟩, ⟨1455, 1463, 128, 19, 4, 1⟩,
   ⟨1463, 1471, 128, 19, 4, 1⟩, ⟨1471, 1479, 128, 19, 4, 1⟩, ⟨1479, 1487, 128, 19, 4, 1⟩,
   ⟨1487, 1495, 128, 19, 4, 1⟩, ⟨1495, 1503, 128, 19, 4, 1⟩, ⟨1503, 1511, 128, 19, 4, 1⟩,
   ⟨1511, 1519, 128, 19, 4, 1⟩, ⟨1519, 1535, 128, 19, 6, 2⟩, ⟨1535, 1551, 128, 19, 5, 1⟩,
   ⟨1551, 1567, 128, 18, 5, 1⟩, ⟨1567, 1583, 128, 18, 4, 1⟩, ⟨1583, 1599, 128, 18, 4, 1⟩,
   ⟨1599, 1615, 128, 18, 4, 1⟩, ⟨1615, 1631, 128, 18, 4, 1⟩, ⟨1631, 1647, 128, 18, 4, 1⟩]
def pcp001_ev4_s0_boxes_c4 : List EvenFastBox :=
  [⟨1647, 1663, 128, 18, 4, 1⟩, ⟨1663, 1679, 128, 18, 4, 1⟩, ⟨1679, 1695, 128, 18, 4, 1⟩,
   ⟨1695, 1711, 128, 18, 4, 1⟩, ⟨1711, 1727, 128, 18, 4, 1⟩, ⟨1727, 1743, 128, 18, 4, 1⟩,
   ⟨1743, 1759, 128, 18, 4, 1⟩, ⟨1759, 1775, 128, 18, 4, 1⟩, ⟨1775, 1791, 128, 18, 3, 1⟩,
   ⟨1791, 1807, 128, 18, 3, 1⟩, ⟨1807, 1823, 128, 17, 3, 1⟩, ⟨1823, 1839, 128, 17, 3, 1⟩,
   ⟨1839, 1855, 128, 17, 3, 1⟩, ⟨1855, 1871, 128, 17, 3, 1⟩, ⟨1871, 1887, 128, 17, 3, 1⟩,
   ⟨1887, 1919, 128, 17, 5, 1⟩, ⟨1919, 1951, 128, 17, 4, 1⟩, ⟨1951, 1983, 128, 17, 4, 1⟩,
   ⟨1983, 2015, 128, 17, 4, 1⟩, ⟨2015, 2047, 128, 17, 4, 1⟩, ⟨2047, 2079, 128, 17, 4, 1⟩,
   ⟨2079, 2111, 128, 16, 3, 1⟩, ⟨2111, 2143, 128, 16, 3, 1⟩, ⟨2143, 2175, 128, 16, 3, 1⟩,
   ⟨2175, 2207, 128, 16, 3, 1⟩, ⟨2207, 2239, 128, 16, 3, 1⟩, ⟨2239, 2271, 128, 16, 3, 1⟩,
   ⟨2271, 2303, 128, 16, 3, 1⟩, ⟨2303, 2335, 128, 16, 3, 1⟩, ⟨2335, 2367, 128, 15, 3, 1⟩,
   ⟨2367, 2399, 128, 15, 3, 1⟩, ⟨2399, 2431, 128, 15, 3, 1⟩, ⟨2431, 2463, 128, 15, 3, 1⟩,
   ⟨2463, 2495, 128, 15, 3, 1⟩, ⟨2495, 2527, 128, 15, 3, 1⟩, ⟨2527, 2559, 128, 15, 3, 1⟩,
   ⟨2559, 2623, 128, 15, 4, 1⟩, ⟨2623, 2687, 128, 14, 4, 1⟩, ⟨2687, 2751, 128, 14, 3, 1⟩,
   ⟨2751, 2815, 128, 14, 3, 1⟩, ⟨2815, 2879, 128, 14, 3, 1⟩, ⟨2879, 2943, 128, 13, 3, 1⟩,
   ⟨2943, 3007, 128, 13, 3, 1⟩, ⟨3007, 3071, 128, 13, 3, 1⟩, ⟨3071, 3135, 128, 13, 3, 1⟩,
   ⟨3135, 3199, 128, 12, 3, 1⟩, ⟨3199, 3263, 128, 12, 3, 1⟩, ⟨3263, 3327, 128, 12, 3, 1⟩,
   ⟨3327, 3391, 128, 12, 3, 1⟩, ⟨3391, 3455, 128, 11, 3, 1⟩, ⟨3455, 3519, 128, 11, 3, 1⟩,
   ⟨3519, 3583, 128, 11, 3, 1⟩, ⟨3583, 3647, 128, 11, 3, 1⟩, ⟨3647, 3711, 128, 10, 3, 1⟩,
   ⟨3711, 3775, 128, 10, 3, 1⟩, ⟨3775, 3839, 128, 10, 3, 1⟩, ⟨3839, 3903, 128, 10, 2, 1⟩,
   ⟨3903, 4031, 128, 9, 4, 1⟩, ⟨4031, 4159, 128, 9, 3, 1⟩, ⟨4159, 4287, 128, 8, 3, 1⟩]
def pcp001_ev4_s0_boxes_c5 : List EvenFastBox :=
  [⟨4287, 4415, 128, 8, 3, 1⟩, ⟨4415, 4543, 128, 7, 3, 1⟩, ⟨4543, 4671, 128, 7, 3, 1⟩,
   ⟨4671, 4799, 128, 6, 3, 1⟩, ⟨4799, 4927, 128, 6, 3, 1⟩, ⟨4927, 5055, 128, 5, 3, 1⟩,
   ⟨5055, 5183, 128, 5, 3, 1⟩, ⟨5183, 5311, 128, 4, 3, 1⟩, ⟨5311, 5439, 128, 4, 3, 1⟩,
   ⟨5439, 5567, 128, 3, 3, 1⟩, ⟨5567, 5695, 128, 3, 2, 1⟩, ⟨5695, 5823, 128, 2, 2, 1⟩,
   ⟨5823, 5951, 128, 2, 2, 1⟩, ⟨5951, 6144, 128, 1, 1, 1⟩]
def pcp001_ev4_s0_boxes : List EvenFastBox :=
  pcp001_ev4_s0_boxes_c0 ++ pcp001_ev4_s0_boxes_c1 ++ pcp001_ev4_s0_boxes_c2 ++
  pcp001_ev4_s0_boxes_c3 ++ pcp001_ev4_s0_boxes_c4 ++ pcp001_ev4_s0_boxes_c5
private theorem pcp001_ev4_s0_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp001_m11 pcp001_m12 pcp001_m22
      pcp001_m11Col pcp001_m12Col pcp001_m22Col
      pcp001_hsI pcp001_hσI pcp001_heI
      4 48 1 6144 128
      781 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp001_m11 pcp001_m12 pcp001_m22
      pcp001_m11Col pcp001_m12Col pcp001_m22Col
      pcp001_hsI pcp001_hσI pcp001_heI
      4 48 1 6144 128
      321 64 (pcp001_ev4_s0_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_59 <|
  hr
private theorem pcp001_ev4_s0_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp001_m11 pcp001_m12 pcp001_m22
      pcp001_m11Col pcp001_m12Col pcp001_m22Col
      pcp001_hsI pcp001_hσI pcp001_heI
      4 48 1 6144 128
      1001 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp001_m11 pcp001_m12 pcp001_m22
      pcp001_m11Col pcp001_m12Col pcp001_m22Col
      pcp001_hsI pcp001_hσI pcp001_heI
      4 48 1 6144 128
      781 128 (pcp001_ev4_s0_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_119 <|
  hr
private theorem pcp001_ev4_s0_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp001_m11 pcp001_m12 pcp001_m22
      pcp001_m11Col pcp001_m12Col pcp001_m22Col
      pcp001_hsI pcp001_hσI pcp001_heI
      4 48 1 6144 128
      1199 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp001_m11 pcp001_m12 pcp001_m22
      pcp001_m11Col pcp001_m12Col pcp001_m22Col
      pcp001_hsI pcp001_hσI pcp001_heI
      4 48 1 6144 128
      1001 128 (pcp001_ev4_s0_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_179 <|
  hr
private theorem pcp001_ev4_s0_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp001_m11 pcp001_m12 pcp001_m22
      pcp001_m11Col pcp001_m12Col pcp001_m22Col
      pcp001_hsI pcp001_hσI pcp001_heI
      4 48 1 6144 128
      1647 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp001_m11 pcp001_m12 pcp001_m22
      pcp001_m11Col pcp001_m12Col pcp001_m22Col
      pcp001_hsI pcp001_hσI pcp001_heI
      4 48 1 6144 128
      1199 128 (pcp001_ev4_s0_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_239 <|
  hr
private theorem pcp001_ev4_s0_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp001_m11 pcp001_m12 pcp001_m22
      pcp001_m11Col pcp001_m12Col pcp001_m22Col
      pcp001_hsI pcp001_hσI pcp001_heI
      4 48 1 6144 128
      4287 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp001_m11 pcp001_m12 pcp001_m22
      pcp001_m11Col pcp001_m12Col pcp001_m22Col
      pcp001_hsI pcp001_hσI pcp001_heI
      4 48 1 6144 128
      1647 128 (pcp001_ev4_s0_boxes_c4 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_242 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_243 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_244 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_245 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_246 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_247 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_248 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_249 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_250 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_251 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_252 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_253 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_254 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_255 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_256 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_257 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_258 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_259 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_260 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_261 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_262 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_263 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_264 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_265 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_266 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_267 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_268 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_269 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_270 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_271 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_272 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_273 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_274 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_275 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_276 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_277 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_278 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_279 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_280 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_281 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_282 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_283 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_284 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_285 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_286 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_287 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_288 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_289 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_290 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_291 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_292 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_293 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_294 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_295 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_296 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_297 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_298 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_299 <|
  hr
private theorem pcp001_ev4_s0_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp001_m11 pcp001_m12 pcp001_m22
      pcp001_m11Col pcp001_m12Col pcp001_m22Col
      pcp001_hsI pcp001_hσI pcp001_heI
      4 48 1 6144 128
      4287 128 pcp001_ev4_s0_boxes_c5 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_300 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_301 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_302 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_303 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_304 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_305 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_306 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_307 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_308 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_309 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_310 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_311 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_312 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp001_ev4_s0_313 <|
  checkEvenSegFast_nil (by decide)
theorem pcp001_ev4_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp001_m11 pcp001_m12 pcp001_m22
      pcp001_m11Col pcp001_m12Col pcp001_m22Col
      pcp001_hsI pcp001_hσI pcp001_heI
      4 48 1 6144 128
      321 64 pcp001_ev4_s0_boxes = true :=
  pcp001_ev4_s0_ok_s0 <|
  pcp001_ev4_s0_ok_s1 <|
  pcp001_ev4_s0_ok_s2 <|
  pcp001_ev4_s0_ok_s3 <|
  pcp001_ev4_s0_ok_s4 <|
  pcp001_ev4_s0_ok_last

theorem pcp001_ev4_s0 :
    OnRect 515 517 1280 1290 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 4
        321 64 6144 128) :=
  pcp001_evenSeg 4 321 64 (by decide) 6144 128 (by decide)
    pcp001_ev4_s0_boxes rfl pcp001_ev4_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
