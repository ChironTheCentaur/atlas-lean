/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1005Core

/-!
# Mixed Odd Chunk 4 for `[0.516,0.517]x[1.4025,1.403]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t10_05` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_05_od4_0 :
    m9t10_05_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_1 :
    m9t10_05_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_2 :
    m9t10_05_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_3 :
    m9t10_05_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_4 :
    m9t10_05_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_5 :
    m9t10_05_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_6 :
    m9t10_05_odBoxOk 4
      ⟨176, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_7 :
    m9t10_05_odBoxOk 4
      ⟨177, 178, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_8 :
    m9t10_05_odBoxOk 4
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_9 :
    m9t10_05_odBoxOk 4
      ⟨179, 180, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_10 :
    m9t10_05_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_11 :
    m9t10_05_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_12 :
    m9t10_05_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_13 :
    m9t10_05_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_14 :
    m9t10_05_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_15 :
    m9t10_05_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_16 :
    m9t10_05_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_17 :
    m9t10_05_odBoxOk 4
      ⟨187, 188, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_18 :
    m9t10_05_odBoxOk 4
      ⟨188, 189, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_19 :
    m9t10_05_odBoxOk 4
      ⟨378, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_20 :
    m9t10_05_odBoxOk 4
      ⟨379, 380, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_21 :
    m9t10_05_odBoxOk 4
      ⟨380, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_22 :
    m9t10_05_odBoxOk 4
      ⟨381, 382, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_23 :
    m9t10_05_odBoxOk 4
      ⟨382, 383, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_24 :
    m9t10_05_odBoxOk 4
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_25 :
    m9t10_05_odBoxOk 4
      ⟨384, 385, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_26 :
    m9t10_05_odBoxOk 4
      ⟨385, 386, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_27 :
    m9t10_05_odBoxOk 4
      ⟨772, 773, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_28 :
    m9t10_05_odBoxOk 4
      ⟨773, 774, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_29 :
    m9t10_05_odBoxOk 4
      ⟨774, 775, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_30 :
    m9t10_05_odBoxOk 4
      ⟨775, 776, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_31 :
    m9t10_05_odBoxOk 4
      ⟨776, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_32 :
    m9t10_05_odBoxOk 4
      ⟨777, 778, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_33 :
    m9t10_05_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_34 :
    m9t10_05_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_35 :
    m9t10_05_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_36 :
    m9t10_05_odBoxOk 4
      ⟨781, 782, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_37 :
    m9t10_05_odBoxOk 4
      ⟨782, 783, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_38 :
    m9t10_05_odBoxOk 4
      ⟨783, 785, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_39 :
    m9t10_05_odBoxOk 4
      ⟨785, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_40 :
    m9t10_05_odBoxOk 4
      ⟨787, 789, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_41 :
    m9t10_05_odBoxOk 4
      ⟨789, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_42 :
    m9t10_05_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_43 :
    m9t10_05_odBoxOk 4
      ⟨793, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_44 :
    m9t10_05_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_45 :
    m9t10_05_odBoxOk 4
      ⟨797, 799, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_46 :
    m9t10_05_odBoxOk 4
      ⟨799, 801, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_47 :
    m9t10_05_odBoxOk 4
      ⟨801, 805, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_48 :
    m9t10_05_odBoxOk 4
      ⟨805, 809, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_49 :
    m9t10_05_odBoxOk 4
      ⟨809, 813, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_50 :
    m9t10_05_odBoxOk 4
      ⟨813, 817, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_51 :
    m9t10_05_odBoxOk 4
      ⟨817, 821, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_52 :
    m9t10_05_odBoxOk 4
      ⟨821, 825, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_53 :
    m9t10_05_odBoxOk 4
      ⟨825, 829, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_54 :
    m9t10_05_odBoxOk 4
      ⟨829, 833, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_55 :
    m9t10_05_odBoxOk 4
      ⟨833, 837, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_56 :
    m9t10_05_odBoxOk 4
      ⟨837, 841, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_57 :
    m9t10_05_odBoxOk 4
      ⟨841, 845, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_58 :
    m9t10_05_odBoxOk 4
      ⟨845, 849, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_59 :
    m9t10_05_odBoxOk 4
      ⟨849, 853, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_60 :
    m9t10_05_odBoxOk 4
      ⟨853, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_61 :
    m9t10_05_odBoxOk 4
      ⟨857, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_62 :
    m9t10_05_odBoxOk 4
      ⟨861, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_63 :
    m9t10_05_odBoxOk 4
      ⟨865, 869, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_64 :
    m9t10_05_odBoxOk 4
      ⟨869, 873, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_65 :
    m9t10_05_odBoxOk 4
      ⟨873, 877, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_66 :
    m9t10_05_odBoxOk 4
      ⟨877, 881, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_67 :
    m9t10_05_odBoxOk 4
      ⟨881, 885, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_68 :
    m9t10_05_odBoxOk 4
      ⟨885, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_69 :
    m9t10_05_odBoxOk 4
      ⟨893, 901, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_70 :
    m9t10_05_odBoxOk 4
      ⟨901, 909, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_71 :
    m9t10_05_odBoxOk 4
      ⟨909, 917, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_72 :
    m9t10_05_odBoxOk 4
      ⟨917, 925, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_73 :
    m9t10_05_odBoxOk 4
      ⟨925, 933, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_74 :
    m9t10_05_odBoxOk 4
      ⟨933, 941, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_75 :
    m9t10_05_odBoxOk 4
      ⟨941, 949, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_76 :
    m9t10_05_odBoxOk 4
      ⟨949, 957, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_77 :
    m9t10_05_odBoxOk 4
      ⟨957, 965, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_78 :
    m9t10_05_odBoxOk 4
      ⟨965, 973, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_79 :
    m9t10_05_odBoxOk 4
      ⟨973, 981, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_80 :
    m9t10_05_odBoxOk 4
      ⟨981, 989, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_81 :
    m9t10_05_odBoxOk 4
      ⟨989, 997, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_82 :
    m9t10_05_odBoxOk 4
      ⟨997, 1005, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_83 :
    m9t10_05_odBoxOk 4
      ⟨1005, 1009, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_84 :
    m9t10_05_odBoxOk 4
      ⟨1009, 1013, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_85 :
    m9t10_05_odBoxOk 4
      ⟨1013, 1017, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_86 :
    m9t10_05_odBoxOk 4
      ⟨1017, 1021, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_87 :
    m9t10_05_odBoxOk 4
      ⟨1021, 1025, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_88 :
    m9t10_05_odBoxOk 4
      ⟨1025, 1029, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_89 :
    m9t10_05_odBoxOk 4
      ⟨1029, 1033, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_90 :
    m9t10_05_odBoxOk 4
      ⟨1033, 1037, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_91 :
    m9t10_05_odBoxOk 4
      ⟨1037, 1041, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_92 :
    m9t10_05_odBoxOk 4
      ⟨1041, 1045, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_93 :
    m9t10_05_odBoxOk 4
      ⟨1045, 1049, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_94 :
    m9t10_05_odBoxOk 4
      ⟨1049, 1053, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_95 :
    m9t10_05_odBoxOk 4
      ⟨1053, 1061, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_96 :
    m9t10_05_odBoxOk 4
      ⟨1061, 1069, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_97 :
    m9t10_05_odBoxOk 4
      ⟨1069, 1077, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_98 :
    m9t10_05_odBoxOk 4
      ⟨1077, 1085, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_99 :
    m9t10_05_odBoxOk 4
      ⟨1085, 1093, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_100 :
    m9t10_05_odBoxOk 4
      ⟨1093, 1101, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_101 :
    m9t10_05_odBoxOk 4
      ⟨1101, 1109, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_102 :
    m9t10_05_odBoxOk 4
      ⟨1109, 1117, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_103 :
    m9t10_05_odBoxOk 4
      ⟨1117, 1125, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_104 :
    m9t10_05_odBoxOk 4
      ⟨1125, 1133, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_105 :
    m9t10_05_odBoxOk 4
      ⟨1133, 1141, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_106 :
    m9t10_05_odBoxOk 4
      ⟨1141, 1149, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_107 :
    m9t10_05_odBoxOk 4
      ⟨1149, 1157, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_108 :
    m9t10_05_odBoxOk 4
      ⟨1157, 1165, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_109 :
    m9t10_05_odBoxOk 4
      ⟨1165, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_110 :
    m9t10_05_odBoxOk 4
      ⟨1173, 1181, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_111 :
    m9t10_05_odBoxOk 4
      ⟨1181, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_112 :
    m9t10_05_odBoxOk 4
      ⟨1189, 1197, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_113 :
    m9t10_05_odBoxOk 4
      ⟨1197, 1205, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_114 :
    m9t10_05_odBoxOk 4
      ⟨1205, 1221, 128, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_115 :
    m9t10_05_odBoxOk 4
      ⟨1221, 1237, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_116 :
    m9t10_05_odBoxOk 4
      ⟨1237, 1253, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_117 :
    m9t10_05_odBoxOk 4
      ⟨1253, 1269, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_118 :
    m9t10_05_odBoxOk 4
      ⟨1269, 1285, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_119 :
    m9t10_05_odBoxOk 4
      ⟨1285, 1301, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_120 :
    m9t10_05_odBoxOk 4
      ⟨1301, 1317, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_121 :
    m9t10_05_odBoxOk 4
      ⟨1317, 1333, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_122 :
    m9t10_05_odBoxOk 4
      ⟨1333, 1349, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_123 :
    m9t10_05_odBoxOk 4
      ⟨1349, 1365, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_124 :
    m9t10_05_odBoxOk 4
      ⟨1365, 1381, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_125 :
    m9t10_05_odBoxOk 4
      ⟨1381, 1397, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_126 :
    m9t10_05_odBoxOk 4
      ⟨1397, 1413, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_127 :
    m9t10_05_odBoxOk 4
      ⟨1413, 1445, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_128 :
    m9t10_05_odBoxOk 4
      ⟨1445, 1477, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_129 :
    m9t10_05_odBoxOk 4
      ⟨1477, 1509, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_130 :
    m9t10_05_odBoxOk 4
      ⟨1509, 1541, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_131 :
    m9t10_05_odBoxOk 4
      ⟨1541, 1573, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_132 :
    m9t10_05_odBoxOk 4
      ⟨1573, 1605, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_133 :
    m9t10_05_odBoxOk 4
      ⟨1605, 1637, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_134 :
    m9t10_05_odBoxOk 4
      ⟨1637, 1669, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_135 :
    m9t10_05_odBoxOk 4
      ⟨1669, 1701, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_136 :
    m9t10_05_odBoxOk 4
      ⟨1701, 1733, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_137 :
    m9t10_05_odBoxOk 4
      ⟨1733, 1765, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_138 :
    m9t10_05_odBoxOk 4
      ⟨1765, 1797, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_139 :
    m9t10_05_odBoxOk 4
      ⟨1797, 1829, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_140 :
    m9t10_05_odBoxOk 4
      ⟨1829, 1893, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_141 :
    m9t10_05_odBoxOk 4
      ⟨1893, 1957, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_142 :
    m9t10_05_odBoxOk 4
      ⟨1957, 2021, 128, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_143 :
    m9t10_05_odBoxOk 4
      ⟨2021, 2085, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_144 :
    m9t10_05_odBoxOk 4
      ⟨2085, 2149, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_145 :
    m9t10_05_odBoxOk 4
      ⟨2149, 2213, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_146 :
    m9t10_05_odBoxOk 4
      ⟨2213, 2277, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_147 :
    m9t10_05_odBoxOk 4
      ⟨2277, 2341, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_148 :
    m9t10_05_odBoxOk 4
      ⟨2341, 2405, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_149 :
    m9t10_05_odBoxOk 4
      ⟨2405, 2469, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_150 :
    m9t10_05_odBoxOk 4
      ⟨2469, 2533, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_151 :
    m9t10_05_odBoxOk 4
      ⟨2533, 2597, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_152 :
    m9t10_05_odBoxOk 4
      ⟨2597, 2725, 128, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_153 :
    m9t10_05_odBoxOk 4
      ⟨2725, 2853, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_154 :
    m9t10_05_odBoxOk 4
      ⟨2853, 2981, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_155 :
    m9t10_05_odBoxOk 4
      ⟨2981, 3109, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_156 :
    m9t10_05_odBoxOk 4
      ⟨3109, 3237, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_157 :
    m9t10_05_odBoxOk 4
      ⟨3237, 3365, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_158 :
    m9t10_05_odBoxOk 4
      ⟨3365, 3493, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_159 :
    m9t10_05_odBoxOk 4
      ⟨3493, 3621, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_160 :
    m9t10_05_odBoxOk 4
      ⟨3621, 3749, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_161 :
    m9t10_05_odBoxOk 4
      ⟨3749, 3877, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_162 :
    m9t10_05_odBoxOk 4
      ⟨3877, 4005, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_163 :
    m9t10_05_odBoxOk 4
      ⟨4005, 4133, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_164 :
    m9t10_05_odBoxOk 4
      ⟨4133, 4389, 128, 16, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_165 :
    m9t10_05_odBoxOk 4
      ⟨4389, 4645, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_166 :
    m9t10_05_odBoxOk 4
      ⟨4645, 4901, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_167 :
    m9t10_05_odBoxOk 4
      ⟨4901, 5157, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_168 :
    m9t10_05_odBoxOk 4
      ⟨5157, 5413, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_169 :
    m9t10_05_odBoxOk 4
      ⟨5413, 5669, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_170 :
    m9t10_05_odBoxOk 4
      ⟨11338, 11813, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_171 :
    m9t10_05_odBoxOk 4
      ⟨11813, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_05_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_05_pPos m9t10_05_pNeg m9t10_05_pPosCol m9t10_05_pNegCol
      1032 1034 2805 2806 2000 4
      48 1
      853 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_05_pPos m9t10_05_pNeg m9t10_05_pPosCol m9t10_05_pNegCol
      1032 1034 2805 2806 2000 4
      48 1
      5 1 (m9t10_05_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_59 <|
  hr
private theorem m9t10_05_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_05_pPos m9t10_05_pNeg m9t10_05_pPosCol m9t10_05_pNegCol
      1032 1034 2805 2806 2000 4
      48 1
      1301 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_05_pPos m9t10_05_pNeg m9t10_05_pPosCol m9t10_05_pNegCol
      1032 1034 2805 2806 2000 4
      48 1
      853 128 (m9t10_05_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_119 <|
  hr
private theorem m9t10_05_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_05_pPos m9t10_05_pNeg m9t10_05_pPosCol m9t10_05_pNegCol
      1032 1034 2805 2806 2000 4
      48 1
      1301 128 m9t10_05_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_05_od4_171 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t10_05_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_05_pPos m9t10_05_pNeg m9t10_05_pPosCol m9t10_05_pNegCol
      1032 1034 2805 2806 2000 4
      48 1
      5 1 m9t10_05_od4_boxes = true :=
  m9t10_05_od4_ok_s0 <|
  m9t10_05_od4_ok_s1 <|
  m9t10_05_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
