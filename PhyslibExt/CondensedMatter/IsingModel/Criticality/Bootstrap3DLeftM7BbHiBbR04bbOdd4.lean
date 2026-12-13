/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR04bbCore

/-!
# Mixed Odd Chunk 4 for `[0.514625,0.515]x[1.375078,1.375781]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7hbbr_04bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_04bb_od4_0 :
    m7hbbr_04bb_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_1 :
    m7hbbr_04bb_odBoxOk 4
      ⟨41, 42, 8, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_2 :
    m7hbbr_04bb_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_3 :
    m7hbbr_04bb_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_4 :
    m7hbbr_04bb_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_5 :
    m7hbbr_04bb_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_6 :
    m7hbbr_04bb_odBoxOk 4
      ⟨176, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_7 :
    m7hbbr_04bb_odBoxOk 4
      ⟨177, 178, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_8 :
    m7hbbr_04bb_odBoxOk 4
      ⟨178, 179, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_9 :
    m7hbbr_04bb_odBoxOk 4
      ⟨179, 180, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_10 :
    m7hbbr_04bb_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_11 :
    m7hbbr_04bb_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_12 :
    m7hbbr_04bb_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_13 :
    m7hbbr_04bb_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_14 :
    m7hbbr_04bb_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_15 :
    m7hbbr_04bb_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_16 :
    m7hbbr_04bb_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_17 :
    m7hbbr_04bb_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_18 :
    m7hbbr_04bb_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_19 :
    m7hbbr_04bb_odBoxOk 4
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_20 :
    m7hbbr_04bb_odBoxOk 4
      ⟨190, 191, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_21 :
    m7hbbr_04bb_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_22 :
    m7hbbr_04bb_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_23 :
    m7hbbr_04bb_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_24 :
    m7hbbr_04bb_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_25 :
    m7hbbr_04bb_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_26 :
    m7hbbr_04bb_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_27 :
    m7hbbr_04bb_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_28 :
    m7hbbr_04bb_odBoxOk 4
      ⟨389, 390, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_29 :
    m7hbbr_04bb_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_30 :
    m7hbbr_04bb_odBoxOk 4
      ⟨781, 782, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_31 :
    m7hbbr_04bb_odBoxOk 4
      ⟨782, 783, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_32 :
    m7hbbr_04bb_odBoxOk 4
      ⟨783, 784, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_33 :
    m7hbbr_04bb_odBoxOk 4
      ⟨784, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_34 :
    m7hbbr_04bb_odBoxOk 4
      ⟨785, 786, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_35 :
    m7hbbr_04bb_odBoxOk 4
      ⟨786, 787, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_36 :
    m7hbbr_04bb_odBoxOk 4
      ⟨787, 789, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_37 :
    m7hbbr_04bb_odBoxOk 4
      ⟨789, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_38 :
    m7hbbr_04bb_odBoxOk 4
      ⟨791, 793, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_39 :
    m7hbbr_04bb_odBoxOk 4
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_40 :
    m7hbbr_04bb_odBoxOk 4
      ⟨795, 797, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_41 :
    m7hbbr_04bb_odBoxOk 4
      ⟨797, 799, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_42 :
    m7hbbr_04bb_odBoxOk 4
      ⟨799, 801, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_43 :
    m7hbbr_04bb_odBoxOk 4
      ⟨801, 803, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_44 :
    m7hbbr_04bb_odBoxOk 4
      ⟨803, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_45 :
    m7hbbr_04bb_odBoxOk 4
      ⟨805, 809, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_46 :
    m7hbbr_04bb_odBoxOk 4
      ⟨809, 813, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_47 :
    m7hbbr_04bb_odBoxOk 4
      ⟨813, 817, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_48 :
    m7hbbr_04bb_odBoxOk 4
      ⟨817, 821, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_49 :
    m7hbbr_04bb_odBoxOk 4
      ⟨821, 825, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_50 :
    m7hbbr_04bb_odBoxOk 4
      ⟨825, 829, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_51 :
    m7hbbr_04bb_odBoxOk 4
      ⟨829, 833, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_52 :
    m7hbbr_04bb_odBoxOk 4
      ⟨833, 837, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_53 :
    m7hbbr_04bb_odBoxOk 4
      ⟨837, 841, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_54 :
    m7hbbr_04bb_odBoxOk 4
      ⟨841, 845, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_55 :
    m7hbbr_04bb_odBoxOk 4
      ⟨845, 849, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_56 :
    m7hbbr_04bb_odBoxOk 4
      ⟨849, 853, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_57 :
    m7hbbr_04bb_odBoxOk 4
      ⟨853, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_58 :
    m7hbbr_04bb_odBoxOk 4
      ⟨857, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_59 :
    m7hbbr_04bb_odBoxOk 4
      ⟨861, 869, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_60 :
    m7hbbr_04bb_odBoxOk 4
      ⟨869, 877, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_61 :
    m7hbbr_04bb_odBoxOk 4
      ⟨877, 885, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_62 :
    m7hbbr_04bb_odBoxOk 4
      ⟨885, 893, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_63 :
    m7hbbr_04bb_odBoxOk 4
      ⟨893, 901, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_64 :
    m7hbbr_04bb_odBoxOk 4
      ⟨901, 909, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_65 :
    m7hbbr_04bb_odBoxOk 4
      ⟨909, 917, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_66 :
    m7hbbr_04bb_odBoxOk 4
      ⟨917, 925, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_67 :
    m7hbbr_04bb_odBoxOk 4
      ⟨925, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_68 :
    m7hbbr_04bb_odBoxOk 4
      ⟨933, 941, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_69 :
    m7hbbr_04bb_odBoxOk 4
      ⟨941, 949, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_70 :
    m7hbbr_04bb_odBoxOk 4
      ⟨949, 957, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_71 :
    m7hbbr_04bb_odBoxOk 4
      ⟨957, 965, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_72 :
    m7hbbr_04bb_odBoxOk 4
      ⟨965, 973, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_73 :
    m7hbbr_04bb_odBoxOk 4
      ⟨973, 981, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_74 :
    m7hbbr_04bb_odBoxOk 4
      ⟨981, 989, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_75 :
    m7hbbr_04bb_odBoxOk 4
      ⟨989, 997, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_76 :
    m7hbbr_04bb_odBoxOk 4
      ⟨997, 1005, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_77 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1005, 1013, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_78 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1013, 1021, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_79 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1021, 1029, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_80 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1029, 1037, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_81 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1037, 1045, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_82 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1045, 1053, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_83 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1053, 1061, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_84 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1061, 1069, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_85 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1069, 1077, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_86 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1077, 1085, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_87 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1085, 1093, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_88 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1093, 1101, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_89 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1101, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_90 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1109, 1117, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_91 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1117, 1125, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_92 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1125, 1133, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_93 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1133, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_94 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1141, 1149, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_95 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1149, 1157, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_96 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1157, 1165, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_97 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1165, 1181, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_98 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1181, 1197, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_99 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1197, 1213, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_100 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1213, 1229, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_101 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1229, 1245, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_102 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1245, 1261, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_103 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1261, 1277, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_104 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1277, 1293, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_105 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1293, 1309, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_106 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1309, 1325, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_107 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1325, 1341, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_108 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1341, 1357, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_109 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1357, 1373, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_110 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1373, 1389, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_111 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1389, 1405, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_112 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1405, 1421, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_113 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1421, 1437, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_114 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1437, 1469, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_115 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1469, 1501, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_116 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1501, 1533, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_117 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1533, 1565, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_118 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1565, 1597, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_119 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1597, 1629, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_120 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1629, 1661, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_121 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1661, 1693, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_122 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1693, 1725, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_123 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1725, 1757, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_124 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1757, 1789, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_125 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1789, 1821, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_126 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1821, 1853, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_127 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1853, 1885, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_128 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1885, 1949, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_129 :
    m7hbbr_04bb_odBoxOk 4
      ⟨1949, 2013, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_130 :
    m7hbbr_04bb_odBoxOk 4
      ⟨2013, 2077, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_131 :
    m7hbbr_04bb_odBoxOk 4
      ⟨2077, 2141, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_132 :
    m7hbbr_04bb_odBoxOk 4
      ⟨2141, 2205, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_133 :
    m7hbbr_04bb_odBoxOk 4
      ⟨2205, 2269, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_134 :
    m7hbbr_04bb_odBoxOk 4
      ⟨2269, 2333, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_135 :
    m7hbbr_04bb_odBoxOk 4
      ⟨2333, 2397, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_136 :
    m7hbbr_04bb_odBoxOk 4
      ⟨2397, 2461, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_137 :
    m7hbbr_04bb_odBoxOk 4
      ⟨2461, 2525, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_138 :
    m7hbbr_04bb_odBoxOk 4
      ⟨2525, 2589, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_139 :
    m7hbbr_04bb_odBoxOk 4
      ⟨2589, 2653, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_140 :
    m7hbbr_04bb_odBoxOk 4
      ⟨2653, 2717, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_141 :
    m7hbbr_04bb_odBoxOk 4
      ⟨2717, 2781, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_142 :
    m7hbbr_04bb_odBoxOk 4
      ⟨2781, 2909, 128, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_143 :
    m7hbbr_04bb_odBoxOk 4
      ⟨2909, 3037, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_144 :
    m7hbbr_04bb_odBoxOk 4
      ⟨3037, 3165, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_145 :
    m7hbbr_04bb_odBoxOk 4
      ⟨3165, 3293, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_146 :
    m7hbbr_04bb_odBoxOk 4
      ⟨3293, 3421, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_147 :
    m7hbbr_04bb_odBoxOk 4
      ⟨3421, 3549, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_148 :
    m7hbbr_04bb_odBoxOk 4
      ⟨3549, 3677, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_149 :
    m7hbbr_04bb_odBoxOk 4
      ⟨3677, 3805, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_150 :
    m7hbbr_04bb_odBoxOk 4
      ⟨3805, 3933, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_151 :
    m7hbbr_04bb_odBoxOk 4
      ⟨3933, 4061, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_152 :
    m7hbbr_04bb_odBoxOk 4
      ⟨4061, 4189, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_153 :
    m7hbbr_04bb_odBoxOk 4
      ⟨4189, 4317, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_154 :
    m7hbbr_04bb_odBoxOk 4
      ⟨4317, 4445, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_155 :
    m7hbbr_04bb_odBoxOk 4
      ⟨4445, 4573, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_156 :
    m7hbbr_04bb_odBoxOk 4
      ⟨4573, 4829, 128, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_157 :
    m7hbbr_04bb_odBoxOk 4
      ⟨4829, 5085, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_158 :
    m7hbbr_04bb_odBoxOk 4
      ⟨5085, 5341, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_159 :
    m7hbbr_04bb_odBoxOk 4
      ⟨5341, 5597, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_160 :
    m7hbbr_04bb_odBoxOk 4
      ⟨5597, 5853, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_161 :
    m7hbbr_04bb_odBoxOk 4
      ⟨5853, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_04bb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 4
      48 1
      869 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 4
      48 1
      5 1 (m7hbbr_04bb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_59 <|
  hr
private theorem m7hbbr_04bb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 4
      48 1
      1629 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 4
      48 1
      869 128 (m7hbbr_04bb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_119 <|
  hr
private theorem m7hbbr_04bb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 4
      48 1
      1629 128 m7hbbr_04bb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_04bb_od4_161 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hbbr_04bb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_04bb_pPos m7hbbr_04bb_pNeg m7hbbr_04bb_pPosCol m7hbbr_04bb_pNegCol
      32936 32960 88005 88050 64000 4
      48 1
      5 1 m7hbbr_04bb_od4_boxes = true :=
  m7hbbr_04bb_od4_ok_s0 <|
  m7hbbr_04bb_od4_ok_s1 <|
  m7hbbr_04bb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
