/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP003Core

/-!
# Parent Even Continuum Chunk 3 for `[517/1000,5177/10000]x[1399/1000,6997/5000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp003_ev6_s0_0 :
    pcp003_evBoxOk 6
      ⟨3584, 3585, 512, 25, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_1 :
    pcp003_evBoxOk 6
      ⟨3585, 3587, 512, 25, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_2 :
    pcp003_evBoxOk 6
      ⟨3587, 3591, 512, 21, 8, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_3 :
    pcp003_evBoxOk 6
      ⟨3591, 3593, 512, 25, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_4 :
    pcp003_evBoxOk 6
      ⟨3593, 3595, 512, 25, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_5 :
    pcp003_evBoxOk 6
      ⟨3595, 3597, 512, 25, 9, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_6 :
    pcp003_evBoxOk 6
      ⟨3597, 3598, 512, 25, 8, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_7 :
    pcp003_evBoxOk 6
      ⟨3598, 3599, 512, 25, 9, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_8 :
    pcp003_evBoxOk 6
      ⟨7198, 7199, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_9 :
    pcp003_evBoxOk 6
      ⟨7199, 7200, 1024, 25, 8, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_10 :
    pcp003_evBoxOk 6
      ⟨3600, 3601, 512, 25, 9, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_11 :
    pcp003_evBoxOk 6
      ⟨3601, 3602, 512, 25, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_12 :
    pcp003_evBoxOk 6
      ⟨1801, 1802, 256, 25, 8, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_13 :
    pcp003_evBoxOk 6
      ⟨1802, 1803, 256, 25, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_14 :
    pcp003_evBoxOk 6
      ⟨1803, 1804, 256, 25, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_15 :
    pcp003_evBoxOk 6
      ⟨902, 903, 128, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_16 :
    pcp003_evBoxOk 6
      ⟨903, 904, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_17 :
    pcp003_evBoxOk 6
      ⟨904, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_18 :
    pcp003_evBoxOk 6
      ⟨905, 906, 128, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_19 :
    pcp003_evBoxOk 6
      ⟨453, 454, 64, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_20 :
    pcp003_evBoxOk 6
      ⟨454, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_21 :
    pcp003_evBoxOk 6
      ⟨455, 456, 64, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_22 :
    pcp003_evBoxOk 6
      ⟨456, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_23 :
    pcp003_evBoxOk 6
      ⟨457, 458, 64, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_24 :
    pcp003_evBoxOk 6
      ⟨458, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_25 :
    pcp003_evBoxOk 6
      ⟨459, 460, 64, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_26 :
    pcp003_evBoxOk 6
      ⟨230, 231, 32, 21, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_27 :
    pcp003_evBoxOk 6
      ⟨231, 232, 32, 21, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_28 :
    pcp003_evBoxOk 6
      ⟨232, 233, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_29 :
    pcp003_evBoxOk 6
      ⟨233, 234, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_30 :
    pcp003_evBoxOk 6
      ⟨234, 235, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_31 :
    pcp003_evBoxOk 6
      ⟨235, 236, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_32 :
    pcp003_evBoxOk 6
      ⟨236, 237, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_33 :
    pcp003_evBoxOk 6
      ⟨237, 238, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_34 :
    pcp003_evBoxOk 6
      ⟨238, 239, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_35 :
    pcp003_evBoxOk 6
      ⟨239, 240, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_36 :
    pcp003_evBoxOk 6
      ⟨240, 241, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_37 :
    pcp003_evBoxOk 6
      ⟨241, 242, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_38 :
    pcp003_evBoxOk 6
      ⟨242, 243, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_39 :
    pcp003_evBoxOk 6
      ⟨243, 244, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_40 :
    pcp003_evBoxOk 6
      ⟨244, 245, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_41 :
    pcp003_evBoxOk 6
      ⟨245, 246, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_42 :
    pcp003_evBoxOk 6
      ⟨246, 247, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_43 :
    pcp003_evBoxOk 6
      ⟨247, 248, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_44 :
    pcp003_evBoxOk 6
      ⟨248, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_45 :
    pcp003_evBoxOk 6
      ⟨249, 250, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_46 :
    pcp003_evBoxOk 6
      ⟨250, 251, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_47 :
    pcp003_evBoxOk 6
      ⟨251, 252, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_48 :
    pcp003_evBoxOk 6
      ⟨252, 253, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_49 :
    pcp003_evBoxOk 6
      ⟨253, 254, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_50 :
    pcp003_evBoxOk 6
      ⟨254, 255, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_51 :
    pcp003_evBoxOk 6
      ⟨255, 256, 32, 21, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_52 :
    pcp003_evBoxOk 6
      ⟨256, 257, 32, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_53 :
    pcp003_evBoxOk 6
      ⟨257, 258, 32, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_54 :
    pcp003_evBoxOk 6
      ⟨258, 259, 32, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_55 :
    pcp003_evBoxOk 6
      ⟨259, 260, 32, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_56 :
    pcp003_evBoxOk 6
      ⟨260, 261, 32, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_57 :
    pcp003_evBoxOk 6
      ⟨261, 262, 32, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_58 :
    pcp003_evBoxOk 6
      ⟨262, 263, 32, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_59 :
    pcp003_evBoxOk 6
      ⟨263, 264, 32, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_60 :
    pcp003_evBoxOk 6
      ⟨264, 265, 32, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_61 :
    pcp003_evBoxOk 6
      ⟨530, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_62 :
    pcp003_evBoxOk 6
      ⟨531, 532, 64, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_63 :
    pcp003_evBoxOk 6
      ⟨532, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_64 :
    pcp003_evBoxOk 6
      ⟨533, 534, 64, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_65 :
    pcp003_evBoxOk 6
      ⟨534, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_66 :
    pcp003_evBoxOk 6
      ⟨535, 536, 64, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_67 :
    pcp003_evBoxOk 6
      ⟨536, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_68 :
    pcp003_evBoxOk 6
      ⟨537, 538, 64, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_69 :
    pcp003_evBoxOk 6
      ⟨538, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_70 :
    pcp003_evBoxOk 6
      ⟨539, 540, 64, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_71 :
    pcp003_evBoxOk 6
      ⟨540, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_72 :
    pcp003_evBoxOk 6
      ⟨541, 542, 64, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_73 :
    pcp003_evBoxOk 6
      ⟨542, 543, 64, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_74 :
    pcp003_evBoxOk 6
      ⟨543, 544, 64, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_75 :
    pcp003_evBoxOk 6
      ⟨544, 545, 64, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_76 :
    pcp003_evBoxOk 6
      ⟨545, 546, 64, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_77 :
    pcp003_evBoxOk 6
      ⟨1092, 1093, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_78 :
    pcp003_evBoxOk 6
      ⟨1093, 1094, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_79 :
    pcp003_evBoxOk 6
      ⟨1094, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_80 :
    pcp003_evBoxOk 6
      ⟨1095, 1096, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_81 :
    pcp003_evBoxOk 6
      ⟨1096, 1097, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_82 :
    pcp003_evBoxOk 6
      ⟨1097, 1098, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_83 :
    pcp003_evBoxOk 6
      ⟨1098, 1099, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_84 :
    pcp003_evBoxOk 6
      ⟨1099, 1100, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_85 :
    pcp003_evBoxOk 6
      ⟨1100, 1101, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_86 :
    pcp003_evBoxOk 6
      ⟨1101, 1102, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_87 :
    pcp003_evBoxOk 6
      ⟨1102, 1103, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_88 :
    pcp003_evBoxOk 6
      ⟨1103, 1104, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_89 :
    pcp003_evBoxOk 6
      ⟨1104, 1105, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_90 :
    pcp003_evBoxOk 6
      ⟨1105, 1106, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_91 :
    pcp003_evBoxOk 6
      ⟨1106, 1107, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_92 :
    pcp003_evBoxOk 6
      ⟨1107, 1108, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_93 :
    pcp003_evBoxOk 6
      ⟨1108, 1109, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_94 :
    pcp003_evBoxOk 6
      ⟨1109, 1110, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_95 :
    pcp003_evBoxOk 6
      ⟨1110, 1111, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_96 :
    pcp003_evBoxOk 6
      ⟨1111, 1112, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_97 :
    pcp003_evBoxOk 6
      ⟨1112, 1113, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_98 :
    pcp003_evBoxOk 6
      ⟨1113, 1114, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_99 :
    pcp003_evBoxOk 6
      ⟨1114, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_100 :
    pcp003_evBoxOk 6
      ⟨1115, 1116, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_101 :
    pcp003_evBoxOk 6
      ⟨1116, 1117, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_102 :
    pcp003_evBoxOk 6
      ⟨1117, 1119, 128, 20, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_103 :
    pcp003_evBoxOk 6
      ⟨1119, 1121, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_104 :
    pcp003_evBoxOk 6
      ⟨1121, 1123, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_105 :
    pcp003_evBoxOk 6
      ⟨1123, 1125, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_106 :
    pcp003_evBoxOk 6
      ⟨1125, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_107 :
    pcp003_evBoxOk 6
      ⟨1127, 1129, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_108 :
    pcp003_evBoxOk 6
      ⟨1129, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_109 :
    pcp003_evBoxOk 6
      ⟨1131, 1133, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_110 :
    pcp003_evBoxOk 6
      ⟨1133, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_111 :
    pcp003_evBoxOk 6
      ⟨1135, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_112 :
    pcp003_evBoxOk 6
      ⟨1137, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_113 :
    pcp003_evBoxOk 6
      ⟨1139, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_114 :
    pcp003_evBoxOk 6
      ⟨1141, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_115 :
    pcp003_evBoxOk 6
      ⟨1143, 1147, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_116 :
    pcp003_evBoxOk 6
      ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_117 :
    pcp003_evBoxOk 6
      ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_118 :
    pcp003_evBoxOk 6
      ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_119 :
    pcp003_evBoxOk 6
      ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_120 :
    pcp003_evBoxOk 6
      ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_121 :
    pcp003_evBoxOk 6
      ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_122 :
    pcp003_evBoxOk 6
      ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_123 :
    pcp003_evBoxOk 6
      ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_124 :
    pcp003_evBoxOk 6
      ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_125 :
    pcp003_evBoxOk 6
      ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_126 :
    pcp003_evBoxOk 6
      ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_127 :
    pcp003_evBoxOk 6
      ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_128 :
    pcp003_evBoxOk 6
      ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_129 :
    pcp003_evBoxOk 6
      ⟨1199, 1203, 128, 20, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_130 :
    pcp003_evBoxOk 6
      ⟨1203, 1207, 128, 20, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_131 :
    pcp003_evBoxOk 6
      ⟨1207, 1211, 128, 20, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_132 :
    pcp003_evBoxOk 6
      ⟨1211, 1215, 128, 20, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_133 :
    pcp003_evBoxOk 6
      ⟨1215, 1219, 128, 20, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_134 :
    pcp003_evBoxOk 6
      ⟨1219, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_135 :
    pcp003_evBoxOk 6
      ⟨1223, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_136 :
    pcp003_evBoxOk 6
      ⟨1227, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_137 :
    pcp003_evBoxOk 6
      ⟨1231, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_138 :
    pcp003_evBoxOk 6
      ⟨1235, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_139 :
    pcp003_evBoxOk 6
      ⟨1239, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_140 :
    pcp003_evBoxOk 6
      ⟨1243, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_141 :
    pcp003_evBoxOk 6
      ⟨1247, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_142 :
    pcp003_evBoxOk 6
      ⟨1251, 1255, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_143 :
    pcp003_evBoxOk 6
      ⟨1255, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_144 :
    pcp003_evBoxOk 6
      ⟨1259, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_145 :
    pcp003_evBoxOk 6
      ⟨1263, 1267, 128, 20, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_146 :
    pcp003_evBoxOk 6
      ⟨1267, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_147 :
    pcp003_evBoxOk 6
      ⟨1269, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_148 :
    pcp003_evBoxOk 6
      ⟨1271, 1273, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_149 :
    pcp003_evBoxOk 6
      ⟨1273, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_150 :
    pcp003_evBoxOk 6
      ⟨1275, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_151 :
    pcp003_evBoxOk 6
      ⟨1277, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_152 :
    pcp003_evBoxOk 6
      ⟨1279, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_153 :
    pcp003_evBoxOk 6
      ⟨1281, 1283, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_154 :
    pcp003_evBoxOk 6
      ⟨1283, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_155 :
    pcp003_evBoxOk 6
      ⟨1285, 1287, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_156 :
    pcp003_evBoxOk 6
      ⟨1287, 1289, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_157 :
    pcp003_evBoxOk 6
      ⟨1289, 1291, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_158 :
    pcp003_evBoxOk 6
      ⟨1291, 1293, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_159 :
    pcp003_evBoxOk 6
      ⟨1293, 1294, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_160 :
    pcp003_evBoxOk 6
      ⟨1294, 1295, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_161 :
    pcp003_evBoxOk 6
      ⟨1295, 1296, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_162 :
    pcp003_evBoxOk 6
      ⟨1296, 1297, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_163 :
    pcp003_evBoxOk 6
      ⟨1297, 1298, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_164 :
    pcp003_evBoxOk 6
      ⟨1298, 1299, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_165 :
    pcp003_evBoxOk 6
      ⟨1299, 1300, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_166 :
    pcp003_evBoxOk 6
      ⟨1300, 1301, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_167 :
    pcp003_evBoxOk 6
      ⟨1301, 1302, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_168 :
    pcp003_evBoxOk 6
      ⟨1302, 1303, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_169 :
    pcp003_evBoxOk 6
      ⟨1303, 1304, 128, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_170 :
    pcp003_evBoxOk 6
      ⟨1304, 1305, 128, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_171 :
    pcp003_evBoxOk 6
      ⟨1305, 1306, 128, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_172 :
    pcp003_evBoxOk 6
      ⟨1306, 1307, 128, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_173 :
    pcp003_evBoxOk 6
      ⟨1307, 1308, 128, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_174 :
    pcp003_evBoxOk 6
      ⟨1308, 1309, 128, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_175 :
    pcp003_evBoxOk 6
      ⟨1309, 1310, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_176 :
    pcp003_evBoxOk 6
      ⟨1310, 1311, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_177 :
    pcp003_evBoxOk 6
      ⟨1311, 1312, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_178 :
    pcp003_evBoxOk 6
      ⟨1312, 1313, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_179 :
    pcp003_evBoxOk 6
      ⟨1313, 1314, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_180 :
    pcp003_evBoxOk 6
      ⟨1314, 1315, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_181 :
    pcp003_evBoxOk 6
      ⟨1315, 1316, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_182 :
    pcp003_evBoxOk 6
      ⟨1316, 1317, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_183 :
    pcp003_evBoxOk 6
      ⟨1317, 1318, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_184 :
    pcp003_evBoxOk 6
      ⟨1318, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_185 :
    pcp003_evBoxOk 6
      ⟨1319, 1321, 128, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_186 :
    pcp003_evBoxOk 6
      ⟨1321, 1323, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_187 :
    pcp003_evBoxOk 6
      ⟨1323, 1325, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_188 :
    pcp003_evBoxOk 6
      ⟨1325, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_189 :
    pcp003_evBoxOk 6
      ⟨1327, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_190 :
    pcp003_evBoxOk 6
      ⟨1329, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_191 :
    pcp003_evBoxOk 6
      ⟨1331, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_192 :
    pcp003_evBoxOk 6
      ⟨1333, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_193 :
    pcp003_evBoxOk 6
      ⟨1335, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_194 :
    pcp003_evBoxOk 6
      ⟨1337, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_195 :
    pcp003_evBoxOk 6
      ⟨1339, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_196 :
    pcp003_evBoxOk 6
      ⟨1341, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_197 :
    pcp003_evBoxOk 6
      ⟨1343, 1347, 128, 19, 7, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_198 :
    pcp003_evBoxOk 6
      ⟨1347, 1351, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_199 :
    pcp003_evBoxOk 6
      ⟨1351, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_200 :
    pcp003_evBoxOk 6
      ⟨1355, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_201 :
    pcp003_evBoxOk 6
      ⟨1359, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_202 :
    pcp003_evBoxOk 6
      ⟨1363, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_203 :
    pcp003_evBoxOk 6
      ⟨1367, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_204 :
    pcp003_evBoxOk 6
      ⟨1371, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_205 :
    pcp003_evBoxOk 6
      ⟨1375, 1379, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_206 :
    pcp003_evBoxOk 6
      ⟨1379, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_207 :
    pcp003_evBoxOk 6
      ⟨1383, 1387, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_208 :
    pcp003_evBoxOk 6
      ⟨1387, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_209 :
    pcp003_evBoxOk 6
      ⟨1391, 1395, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_210 :
    pcp003_evBoxOk 6
      ⟨1395, 1399, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_211 :
    pcp003_evBoxOk 6
      ⟨1399, 1403, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_212 :
    pcp003_evBoxOk 6
      ⟨1403, 1407, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_213 :
    pcp003_evBoxOk 6
      ⟨1407, 1411, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_214 :
    pcp003_evBoxOk 6
      ⟨1411, 1415, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_215 :
    pcp003_evBoxOk 6
      ⟨1415, 1423, 128, 19, 6, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_216 :
    pcp003_evBoxOk 6
      ⟨1423, 1431, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_217 :
    pcp003_evBoxOk 6
      ⟨1431, 1439, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_218 :
    pcp003_evBoxOk 6
      ⟨1439, 1447, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_219 :
    pcp003_evBoxOk 6
      ⟨1447, 1455, 128, 19, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_220 :
    pcp003_evBoxOk 6
      ⟨1455, 1463, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_221 :
    pcp003_evBoxOk 6
      ⟨1463, 1471, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_222 :
    pcp003_evBoxOk 6
      ⟨1471, 1479, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_223 :
    pcp003_evBoxOk 6
      ⟨1479, 1487, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_224 :
    pcp003_evBoxOk 6
      ⟨1487, 1495, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_225 :
    pcp003_evBoxOk 6
      ⟨1495, 1503, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_226 :
    pcp003_evBoxOk 6
      ⟨1503, 1511, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_227 :
    pcp003_evBoxOk 6
      ⟨1511, 1519, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_228 :
    pcp003_evBoxOk 6
      ⟨1519, 1527, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_229 :
    pcp003_evBoxOk 6
      ⟨1527, 1535, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_230 :
    pcp003_evBoxOk 6
      ⟨1535, 1543, 128, 19, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_231 :
    pcp003_evBoxOk 6
      ⟨1543, 1551, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_232 :
    pcp003_evBoxOk 6
      ⟨1551, 1559, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_233 :
    pcp003_evBoxOk 6
      ⟨1559, 1567, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_234 :
    pcp003_evBoxOk 6
      ⟨1567, 1575, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_235 :
    pcp003_evBoxOk 6
      ⟨1575, 1583, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_236 :
    pcp003_evBoxOk 6
      ⟨1583, 1591, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_237 :
    pcp003_evBoxOk 6
      ⟨1591, 1599, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_238 :
    pcp003_evBoxOk 6
      ⟨1599, 1607, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_239 :
    pcp003_evBoxOk 6
      ⟨1607, 1623, 128, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_240 :
    pcp003_evBoxOk 6
      ⟨1623, 1639, 128, 18, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_241 :
    pcp003_evBoxOk 6
      ⟨1639, 1655, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_242 :
    pcp003_evBoxOk 6
      ⟨1655, 1671, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_243 :
    pcp003_evBoxOk 6
      ⟨1671, 1687, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_244 :
    pcp003_evBoxOk 6
      ⟨1687, 1703, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_245 :
    pcp003_evBoxOk 6
      ⟨1703, 1719, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_246 :
    pcp003_evBoxOk 6
      ⟨1719, 1735, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_247 :
    pcp003_evBoxOk 6
      ⟨1735, 1751, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_248 :
    pcp003_evBoxOk 6
      ⟨1751, 1767, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_249 :
    pcp003_evBoxOk 6
      ⟨1767, 1783, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_250 :
    pcp003_evBoxOk 6
      ⟨1783, 1799, 128, 18, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_251 :
    pcp003_evBoxOk 6
      ⟨1799, 1815, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_252 :
    pcp003_evBoxOk 6
      ⟨1815, 1831, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_253 :
    pcp003_evBoxOk 6
      ⟨1831, 1847, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_254 :
    pcp003_evBoxOk 6
      ⟨1847, 1863, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_255 :
    pcp003_evBoxOk 6
      ⟨1863, 1879, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_256 :
    pcp003_evBoxOk 6
      ⟨1879, 1895, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_257 :
    pcp003_evBoxOk 6
      ⟨1895, 1911, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_258 :
    pcp003_evBoxOk 6
      ⟨1911, 1927, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_259 :
    pcp003_evBoxOk 6
      ⟨1927, 1943, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_260 :
    pcp003_evBoxOk 6
      ⟨1943, 1959, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_261 :
    pcp003_evBoxOk 6
      ⟨1959, 1975, 128, 17, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_262 :
    pcp003_evBoxOk 6
      ⟨1975, 2007, 128, 17, 5, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_263 :
    pcp003_evBoxOk 6
      ⟨2007, 2039, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_264 :
    pcp003_evBoxOk 6
      ⟨2039, 2071, 128, 17, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_265 :
    pcp003_evBoxOk 6
      ⟨2071, 2103, 128, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_266 :
    pcp003_evBoxOk 6
      ⟨2103, 2135, 128, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_267 :
    pcp003_evBoxOk 6
      ⟨2135, 2167, 128, 16, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_268 :
    pcp003_evBoxOk 6
      ⟨2167, 2199, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_269 :
    pcp003_evBoxOk 6
      ⟨2199, 2231, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_270 :
    pcp003_evBoxOk 6
      ⟨2231, 2263, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_271 :
    pcp003_evBoxOk 6
      ⟨2263, 2295, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_272 :
    pcp003_evBoxOk 6
      ⟨2295, 2327, 128, 16, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_273 :
    pcp003_evBoxOk 6
      ⟨2327, 2359, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_274 :
    pcp003_evBoxOk 6
      ⟨2359, 2391, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_275 :
    pcp003_evBoxOk 6
      ⟨2391, 2423, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_276 :
    pcp003_evBoxOk 6
      ⟨2423, 2455, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_277 :
    pcp003_evBoxOk 6
      ⟨2455, 2487, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_278 :
    pcp003_evBoxOk 6
      ⟨2487, 2519, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_279 :
    pcp003_evBoxOk 6
      ⟨2519, 2551, 128, 15, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_280 :
    pcp003_evBoxOk 6
      ⟨2551, 2615, 128, 15, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_281 :
    pcp003_evBoxOk 6
      ⟨2615, 2679, 128, 14, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_282 :
    pcp003_evBoxOk 6
      ⟨2679, 2743, 128, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_283 :
    pcp003_evBoxOk 6
      ⟨2743, 2807, 128, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_284 :
    pcp003_evBoxOk 6
      ⟨2807, 2871, 128, 14, 3, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_285 :
    pcp003_evBoxOk 6
      ⟨2871, 2935, 128, 13, 4, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_286 :
    pcp003_evBoxOk 6
      ⟨2935, 2999, 128, 13, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_287 :
    pcp003_evBoxOk 6
      ⟨2999, 3063, 128, 13, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_288 :
    pcp003_evBoxOk 6
      ⟨3063, 3127, 128, 13, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_289 :
    pcp003_evBoxOk 6
      ⟨3127, 3191, 128, 12, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_290 :
    pcp003_evBoxOk 6
      ⟨3191, 3255, 128, 12, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_291 :
    pcp003_evBoxOk 6
      ⟨3255, 3319, 128, 12, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_292 :
    pcp003_evBoxOk 6
      ⟨3319, 3383, 128, 12, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_293 :
    pcp003_evBoxOk 6
      ⟨3383, 3447, 128, 11, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_294 :
    pcp003_evBoxOk 6
      ⟨3447, 3511, 128, 11, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_295 :
    pcp003_evBoxOk 6
      ⟨3511, 3575, 128, 11, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_296 :
    pcp003_evBoxOk 6
      ⟨3575, 3639, 128, 11, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_297 :
    pcp003_evBoxOk 6
      ⟨3639, 3703, 128, 10, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_298 :
    pcp003_evBoxOk 6
      ⟨3703, 3831, 128, 10, 4, 1⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_299 :
    pcp003_evBoxOk 6
      ⟨3831, 3959, 128, 10, 4, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_300 :
    pcp003_evBoxOk 6
      ⟨3959, 4087, 128, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_301 :
    pcp003_evBoxOk 6
      ⟨4087, 4215, 128, 9, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_302 :
    pcp003_evBoxOk 6
      ⟨4215, 4343, 128, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_303 :
    pcp003_evBoxOk 6
      ⟨4343, 4471, 128, 8, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_304 :
    pcp003_evBoxOk 6
      ⟨4471, 4599, 128, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_305 :
    pcp003_evBoxOk 6
      ⟨4599, 4727, 128, 7, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_306 :
    pcp003_evBoxOk 6
      ⟨4727, 4855, 128, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_307 :
    pcp003_evBoxOk 6
      ⟨4855, 4983, 128, 6, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_308 :
    pcp003_evBoxOk 6
      ⟨4983, 5111, 128, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_309 :
    pcp003_evBoxOk 6
      ⟨5111, 5239, 128, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_310 :
    pcp003_evBoxOk 6
      ⟨5239, 5367, 128, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_311 :
    pcp003_evBoxOk 6
      ⟨5367, 5495, 128, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_312 :
    pcp003_evBoxOk 6
      ⟨5495, 5623, 128, 3, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_313 :
    pcp003_evBoxOk 6
      ⟨5623, 5751, 128, 3, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_314 :
    pcp003_evBoxOk 6
      ⟨5751, 5879, 128, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_315 :
    pcp003_evBoxOk 6
      ⟨5879, 6007, 128, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp003_ev6_s0_316 :
    pcp003_evBoxOk 6
      ⟨6007, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp003_ev6_s0_boxes_c0 : List EvenFastBox :=
  [⟨3584, 3585, 512, 25, 7, 1⟩, ⟨3585, 3587, 512, 25, 7, 1⟩, ⟨3587, 3591, 512, 21, 8, 1⟩,
   ⟨3591, 3593, 512, 25, 7, 1⟩, ⟨3593, 3595, 512, 25, 7, 1⟩, ⟨3595, 3597, 512, 25, 9, 1⟩,
   ⟨3597, 3598, 512, 25, 8, 1⟩, ⟨3598, 3599, 512, 25, 9, 1⟩, ⟨7198, 7199, 1024, 25, 8, 1⟩,
   ⟨7199, 7200, 1024, 25, 8, 1⟩, ⟨3600, 3601, 512, 25, 9, 1⟩, ⟨3601, 3602, 512, 25, 7, 1⟩,
   ⟨1801, 1802, 256, 25, 8, 1⟩, ⟨1802, 1803, 256, 25, 7, 1⟩, ⟨1803, 1804, 256, 25, 7, 1⟩,
   ⟨902, 903, 128, 21, 7, 1⟩, ⟨903, 904, 128, 21, 6, 1⟩, ⟨904, 905, 128, 21, 6, 1⟩,
   ⟨905, 906, 128, 21, 6, 1⟩, ⟨453, 454, 64, 21, 6, 1⟩, ⟨454, 455, 64, 21, 6, 1⟩,
   ⟨455, 456, 64, 21, 6, 1⟩, ⟨456, 457, 64, 21, 5, 1⟩, ⟨457, 458, 64, 21, 5, 1⟩,
   ⟨458, 459, 64, 21, 5, 1⟩, ⟨459, 460, 64, 21, 5, 1⟩, ⟨230, 231, 32, 21, 7, 1⟩,
   ⟨231, 232, 32, 21, 6, 1⟩, ⟨232, 233, 32, 21, 5, 1⟩, ⟨233, 234, 32, 21, 5, 1⟩,
   ⟨234, 235, 32, 21, 5, 1⟩, ⟨235, 236, 32, 21, 5, 1⟩, ⟨236, 237, 32, 21, 5, 1⟩,
   ⟨237, 238, 32, 21, 5, 1⟩, ⟨238, 239, 32, 21, 5, 1⟩, ⟨239, 240, 32, 21, 5, 1⟩,
   ⟨240, 241, 32, 21, 5, 1⟩, ⟨241, 242, 32, 21, 5, 1⟩, ⟨242, 243, 32, 21, 5, 1⟩,
   ⟨243, 244, 32, 21, 5, 1⟩, ⟨244, 245, 32, 21, 5, 1⟩, ⟨245, 246, 32, 21, 5, 1⟩,
   ⟨246, 247, 32, 21, 5, 1⟩, ⟨247, 248, 32, 21, 5, 1⟩, ⟨248, 249, 32, 21, 5, 1⟩,
   ⟨249, 250, 32, 21, 5, 1⟩, ⟨250, 251, 32, 21, 5, 1⟩, ⟨251, 252, 32, 21, 5, 1⟩,
   ⟨252, 253, 32, 21, 5, 1⟩, ⟨253, 254, 32, 21, 5, 1⟩, ⟨254, 255, 32, 21, 5, 1⟩,
   ⟨255, 256, 32, 21, 5, 1⟩, ⟨256, 257, 32, 20, 5, 1⟩, ⟨257, 258, 32, 20, 5, 1⟩,
   ⟨258, 259, 32, 20, 5, 1⟩, ⟨259, 260, 32, 20, 5, 1⟩, ⟨260, 261, 32, 20, 5, 1⟩,
   ⟨261, 262, 32, 20, 5, 1⟩, ⟨262, 263, 32, 20, 5, 1⟩, ⟨263, 264, 32, 20, 6, 1⟩]
def pcp003_ev6_s0_boxes_c1 : List EvenFastBox :=
  [⟨264, 265, 32, 20, 7, 1⟩, ⟨530, 531, 64, 20, 5, 1⟩, ⟨531, 532, 64, 20, 5, 1⟩,
   ⟨532, 533, 64, 20, 5, 1⟩, ⟨533, 534, 64, 20, 5, 1⟩, ⟨534, 535, 64, 20, 5, 1⟩,
   ⟨535, 536, 64, 20, 5, 1⟩, ⟨536, 537, 64, 20, 5, 1⟩, ⟨537, 538, 64, 20, 5, 1⟩,
   ⟨538, 539, 64, 20, 5, 1⟩, ⟨539, 540, 64, 20, 5, 1⟩, ⟨540, 541, 64, 20, 5, 1⟩,
   ⟨541, 542, 64, 20, 5, 1⟩, ⟨542, 543, 64, 20, 6, 1⟩, ⟨543, 544, 64, 20, 6, 1⟩,
   ⟨544, 545, 64, 20, 6, 1⟩, ⟨545, 546, 64, 20, 7, 1⟩, ⟨1092, 1093, 128, 20, 5, 1⟩,
   ⟨1093, 1094, 128, 20, 5, 1⟩, ⟨1094, 1095, 128, 20, 5, 1⟩, ⟨1095, 1096, 128, 20, 6, 1⟩,
   ⟨1096, 1097, 128, 20, 6, 1⟩, ⟨1097, 1098, 128, 20, 6, 1⟩, ⟨1098, 1099, 128, 20, 6, 1⟩,
   ⟨1099, 1100, 128, 20, 6, 1⟩, ⟨1100, 1101, 128, 20, 6, 1⟩, ⟨1101, 1102, 128, 20, 6, 1⟩,
   ⟨1102, 1103, 128, 20, 6, 1⟩, ⟨1103, 1104, 128, 20, 6, 1⟩, ⟨1104, 1105, 128, 20, 6, 1⟩,
   ⟨1105, 1106, 128, 20, 6, 1⟩, ⟨1106, 1107, 128, 20, 6, 1⟩, ⟨1107, 1108, 128, 20, 6, 1⟩,
   ⟨1108, 1109, 128, 20, 6, 1⟩, ⟨1109, 1110, 128, 20, 6, 1⟩, ⟨1110, 1111, 128, 20, 6, 1⟩,
   ⟨1111, 1112, 128, 20, 6, 1⟩, ⟨1112, 1113, 128, 20, 6, 1⟩, ⟨1113, 1114, 128, 20, 6, 1⟩,
   ⟨1114, 1115, 128, 20, 5, 1⟩, ⟨1115, 1116, 128, 20, 5, 1⟩, ⟨1116, 1117, 128, 20, 5, 1⟩,
   ⟨1117, 1119, 128, 20, 7, 1⟩, ⟨1119, 1121, 128, 20, 6, 1⟩, ⟨1121, 1123, 128, 20, 6, 1⟩,
   ⟨1123, 1125, 128, 20, 5, 1⟩, ⟨1125, 1127, 128, 20, 5, 1⟩, ⟨1127, 1129, 128, 20, 5, 1⟩,
   ⟨1129, 1131, 128, 20, 5, 1⟩, ⟨1131, 1133, 128, 20, 5, 1⟩, ⟨1133, 1135, 128, 20, 5, 1⟩,
   ⟨1135, 1137, 128, 20, 5, 1⟩, ⟨1137, 1139, 128, 20, 5, 1⟩, ⟨1139, 1141, 128, 20, 5, 1⟩,
   ⟨1141, 1143, 128, 20, 5, 1⟩, ⟨1143, 1147, 128, 20, 6, 1⟩, ⟨1147, 1151, 128, 20, 5, 1⟩,
   ⟨1151, 1155, 128, 20, 5, 1⟩, ⟨1155, 1159, 128, 20, 5, 1⟩, ⟨1159, 1163, 128, 20, 5, 1⟩]
def pcp003_ev6_s0_boxes_c2 : List EvenFastBox :=
  [⟨1163, 1167, 128, 20, 5, 1⟩, ⟨1167, 1171, 128, 20, 5, 1⟩, ⟨1171, 1175, 128, 20, 5, 1⟩,
   ⟨1175, 1179, 128, 20, 5, 1⟩, ⟨1179, 1183, 128, 20, 5, 1⟩, ⟨1183, 1187, 128, 20, 5, 1⟩,
   ⟨1187, 1191, 128, 20, 5, 1⟩, ⟨1191, 1195, 128, 20, 5, 1⟩, ⟨1195, 1199, 128, 20, 5, 1⟩,
   ⟨1199, 1203, 128, 20, 4, 1⟩, ⟨1203, 1207, 128, 20, 4, 1⟩, ⟨1207, 1211, 128, 20, 4, 1⟩,
   ⟨1211, 1215, 128, 20, 4, 1⟩, ⟨1215, 1219, 128, 20, 4, 1⟩, ⟨1219, 1223, 128, 20, 5, 1⟩,
   ⟨1223, 1227, 128, 20, 5, 1⟩, ⟨1227, 1231, 128, 20, 5, 1⟩, ⟨1231, 1235, 128, 20, 5, 1⟩,
   ⟨1235, 1239, 128, 20, 5, 1⟩, ⟨1239, 1243, 128, 20, 5, 1⟩, ⟨1243, 1247, 128, 20, 5, 1⟩,
   ⟨1247, 1251, 128, 20, 5, 1⟩, ⟨1251, 1255, 128, 20, 5, 1⟩, ⟨1255, 1259, 128, 20, 5, 1⟩,
   ⟨1259, 1263, 128, 20, 5, 1⟩, ⟨1263, 1267, 128, 20, 6, 1⟩, ⟨1267, 1269, 128, 20, 5, 1⟩,
   ⟨1269, 1271, 128, 20, 5, 1⟩, ⟨1271, 1273, 128, 20, 5, 1⟩, ⟨1273, 1275, 128, 20, 5, 1⟩,
   ⟨1275, 1277, 128, 20, 5, 1⟩, ⟨1277, 1279, 128, 20, 5, 1⟩, ⟨1279, 1281, 128, 20, 5, 1⟩,
   ⟨1281, 1283, 128, 19, 5, 1⟩, ⟨1283, 1285, 128, 19, 5, 1⟩, ⟨1285, 1287, 128, 19, 6, 1⟩,
   ⟨1287, 1289, 128, 19, 6, 1⟩, ⟨1289, 1291, 128, 19, 6, 1⟩, ⟨1291, 1293, 128, 19, 6, 1⟩,
   ⟨1293, 1294, 128, 19, 5, 1⟩, ⟨1294, 1295, 128, 19, 6, 1⟩, ⟨1295, 1296, 128, 19, 6, 1⟩,
   ⟨1296, 1297, 128, 19, 6, 1⟩, ⟨1297, 1298, 128, 19, 6, 1⟩, ⟨1298, 1299, 128, 19, 6, 1⟩,
   ⟨1299, 1300, 128, 19, 6, 1⟩, ⟨1300, 1301, 128, 19, 6, 1⟩, ⟨1301, 1302, 128, 19, 6, 1⟩,
   ⟨1302, 1303, 128, 19, 6, 1⟩, ⟨1303, 1304, 128, 19, 7, 1⟩, ⟨1304, 1305, 128, 19, 7, 1⟩,
   ⟨1305, 1306, 128, 19, 7, 1⟩, ⟨1306, 1307, 128, 19, 7, 1⟩, ⟨1307, 1308, 128, 19, 7, 1⟩,
   ⟨1308, 1309, 128, 19, 7, 1⟩, ⟨1309, 1310, 128, 19, 6, 1⟩, ⟨1310, 1311, 128, 19, 6, 1⟩,
   ⟨1311, 1312, 128, 19, 6, 1⟩, ⟨1312, 1313, 128, 19, 6, 1⟩, ⟨1313, 1314, 128, 19, 6, 1⟩]
def pcp003_ev6_s0_boxes_c3 : List EvenFastBox :=
  [⟨1314, 1315, 128, 19, 6, 1⟩, ⟨1315, 1316, 128, 19, 6, 1⟩, ⟨1316, 1317, 128, 19, 6, 1⟩,
   ⟨1317, 1318, 128, 19, 5, 1⟩, ⟨1318, 1319, 128, 19, 5, 1⟩, ⟨1319, 1321, 128, 19, 7, 1⟩,
   ⟨1321, 1323, 128, 19, 6, 1⟩, ⟨1323, 1325, 128, 19, 6, 1⟩, ⟨1325, 1327, 128, 19, 5, 1⟩,
   ⟨1327, 1329, 128, 19, 5, 1⟩, ⟨1329, 1331, 128, 19, 5, 1⟩, ⟨1331, 1333, 128, 19, 5, 1⟩,
   ⟨1333, 1335, 128, 19, 5, 1⟩, ⟨1335, 1337, 128, 19, 5, 1⟩, ⟨1337, 1339, 128, 19, 5, 1⟩,
   ⟨1339, 1341, 128, 19, 5, 1⟩, ⟨1341, 1343, 128, 19, 5, 1⟩, ⟨1343, 1347, 128, 19, 7, 1⟩,
   ⟨1347, 1351, 128, 19, 6, 1⟩, ⟨1351, 1355, 128, 19, 5, 1⟩, ⟨1355, 1359, 128, 19, 5, 1⟩,
   ⟨1359, 1363, 128, 19, 5, 1⟩, ⟨1363, 1367, 128, 19, 5, 1⟩, ⟨1367, 1371, 128, 19, 5, 1⟩,
   ⟨1371, 1375, 128, 19, 5, 1⟩, ⟨1375, 1379, 128, 19, 5, 1⟩, ⟨1379, 1383, 128, 19, 5, 1⟩,
   ⟨1383, 1387, 128, 19, 5, 1⟩, ⟨1387, 1391, 128, 19, 5, 1⟩, ⟨1391, 1395, 128, 19, 4, 1⟩,
   ⟨1395, 1399, 128, 19, 4, 1⟩, ⟨1399, 1403, 128, 19, 4, 1⟩, ⟨1403, 1407, 128, 19, 4, 1⟩,
   ⟨1407, 1411, 128, 19, 4, 1⟩, ⟨1411, 1415, 128, 19, 4, 1⟩, ⟨1415, 1423, 128, 19, 6, 1⟩,
   ⟨1423, 1431, 128, 19, 5, 1⟩, ⟨1431, 1439, 128, 19, 5, 1⟩, ⟨1439, 1447, 128, 19, 5, 1⟩,
   ⟨1447, 1455, 128, 19, 5, 1⟩, ⟨1455, 1463, 128, 19, 4, 1⟩, ⟨1463, 1471, 128, 19, 4, 1⟩,
   ⟨1471, 1479, 128, 19, 4, 1⟩, ⟨1479, 1487, 128, 19, 4, 1⟩, ⟨1487, 1495, 128, 19, 4, 1⟩,
   ⟨1495, 1503, 128, 19, 4, 1⟩, ⟨1503, 1511, 128, 19, 4, 1⟩, ⟨1511, 1519, 128, 19, 4, 1⟩,
   ⟨1519, 1527, 128, 19, 4, 1⟩, ⟨1527, 1535, 128, 19, 4, 1⟩, ⟨1535, 1543, 128, 19, 4, 1⟩,
   ⟨1543, 1551, 128, 18, 4, 1⟩, ⟨1551, 1559, 128, 18, 4, 1⟩, ⟨1559, 1567, 128, 18, 4, 1⟩,
   ⟨1567, 1575, 128, 18, 4, 1⟩, ⟨1575, 1583, 128, 18, 4, 1⟩, ⟨1583, 1591, 128, 18, 4, 1⟩,
   ⟨1591, 1599, 128, 18, 4, 1⟩, ⟨1599, 1607, 128, 18, 4, 1⟩, ⟨1607, 1623, 128, 18, 5, 1⟩]
def pcp003_ev6_s0_boxes_c4 : List EvenFastBox :=
  [⟨1623, 1639, 128, 18, 5, 1⟩, ⟨1639, 1655, 128, 18, 4, 1⟩, ⟨1655, 1671, 128, 18, 4, 1⟩,
   ⟨1671, 1687, 128, 18, 4, 1⟩, ⟨1687, 1703, 128, 18, 4, 1⟩, ⟨1703, 1719, 128, 18, 4, 1⟩,
   ⟨1719, 1735, 128, 18, 4, 1⟩, ⟨1735, 1751, 128, 18, 4, 1⟩, ⟨1751, 1767, 128, 18, 4, 1⟩,
   ⟨1767, 1783, 128, 18, 4, 1⟩, ⟨1783, 1799, 128, 18, 4, 1⟩, ⟨1799, 1815, 128, 17, 4, 1⟩,
   ⟨1815, 1831, 128, 17, 4, 1⟩, ⟨1831, 1847, 128, 17, 4, 1⟩, ⟨1847, 1863, 128, 17, 4, 1⟩,
   ⟨1863, 1879, 128, 17, 3, 1⟩, ⟨1879, 1895, 128, 17, 3, 1⟩, ⟨1895, 1911, 128, 17, 3, 1⟩,
   ⟨1911, 1927, 128, 17, 3, 1⟩, ⟨1927, 1943, 128, 17, 3, 1⟩, ⟨1943, 1959, 128, 17, 3, 1⟩,
   ⟨1959, 1975, 128, 17, 3, 1⟩, ⟨1975, 2007, 128, 17, 5, 1⟩, ⟨2007, 2039, 128, 17, 4, 1⟩,
   ⟨2039, 2071, 128, 17, 4, 1⟩, ⟨2071, 2103, 128, 16, 4, 1⟩, ⟨2103, 2135, 128, 16, 4, 1⟩,
   ⟨2135, 2167, 128, 16, 4, 1⟩, ⟨2167, 2199, 128, 16, 3, 1⟩, ⟨2199, 2231, 128, 16, 3, 1⟩,
   ⟨2231, 2263, 128, 16, 3, 1⟩, ⟨2263, 2295, 128, 16, 3, 1⟩, ⟨2295, 2327, 128, 16, 3, 1⟩,
   ⟨2327, 2359, 128, 15, 3, 1⟩, ⟨2359, 2391, 128, 15, 3, 1⟩, ⟨2391, 2423, 128, 15, 3, 1⟩,
   ⟨2423, 2455, 128, 15, 3, 1⟩, ⟨2455, 2487, 128, 15, 3, 1⟩, ⟨2487, 2519, 128, 15, 3, 1⟩,
   ⟨2519, 2551, 128, 15, 3, 1⟩, ⟨2551, 2615, 128, 15, 4, 1⟩, ⟨2615, 2679, 128, 14, 4, 1⟩,
   ⟨2679, 2743, 128, 14, 3, 1⟩, ⟨2743, 2807, 128, 14, 3, 1⟩, ⟨2807, 2871, 128, 14, 3, 1⟩,
   ⟨2871, 2935, 128, 13, 4, 0⟩, ⟨2935, 2999, 128, 13, 3, 0⟩, ⟨2999, 3063, 128, 13, 3, 0⟩,
   ⟨3063, 3127, 128, 13, 3, 0⟩, ⟨3127, 3191, 128, 12, 3, 0⟩, ⟨3191, 3255, 128, 12, 3, 0⟩,
   ⟨3255, 3319, 128, 12, 3, 0⟩, ⟨3319, 3383, 128, 12, 3, 0⟩, ⟨3383, 3447, 128, 11, 3, 0⟩,
   ⟨3447, 3511, 128, 11, 3, 0⟩, ⟨3511, 3575, 128, 11, 3, 0⟩, ⟨3575, 3639, 128, 11, 3, 0⟩,
   ⟨3639, 3703, 128, 10, 3, 0⟩, ⟨3703, 3831, 128, 10, 4, 1⟩, ⟨3831, 3959, 128, 10, 4, 0⟩]
def pcp003_ev6_s0_boxes_c5 : List EvenFastBox :=
  [⟨3959, 4087, 128, 9, 3, 0⟩, ⟨4087, 4215, 128, 9, 3, 0⟩, ⟨4215, 4343, 128, 8, 3, 0⟩,
   ⟨4343, 4471, 128, 8, 3, 0⟩, ⟨4471, 4599, 128, 7, 3, 0⟩, ⟨4599, 4727, 128, 7, 3, 0⟩,
   ⟨4727, 4855, 128, 6, 3, 0⟩, ⟨4855, 4983, 128, 6, 3, 0⟩, ⟨4983, 5111, 128, 5, 3, 0⟩,
   ⟨5111, 5239, 128, 5, 3, 0⟩, ⟨5239, 5367, 128, 4, 3, 0⟩, ⟨5367, 5495, 128, 4, 3, 0⟩,
   ⟨5495, 5623, 128, 3, 2, 0⟩, ⟨5623, 5751, 128, 3, 2, 0⟩, ⟨5751, 5879, 128, 2, 2, 0⟩,
   ⟨5879, 6007, 128, 2, 2, 0⟩, ⟨6007, 6144, 128, 1, 1, 0⟩]
def pcp003_ev6_s0_boxes : List EvenFastBox :=
  pcp003_ev6_s0_boxes_c0 ++ pcp003_ev6_s0_boxes_c1 ++ pcp003_ev6_s0_boxes_c2 ++
  pcp003_ev6_s0_boxes_c3 ++ pcp003_ev6_s0_boxes_c4 ++ pcp003_ev6_s0_boxes_c5
private theorem pcp003_ev6_s0_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      6 48 1 6144 128
      264 32 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      6 48 1 6144 128
      3584 512 (pcp003_ev6_s0_boxes_c0 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_23 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_24 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_25 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_26 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_27 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_28 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_29 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_30 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_31 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_32 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_33 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_34 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_35 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_36 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_37 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_38 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_39 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_40 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_41 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_42 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_43 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_44 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_45 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_46 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_47 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_48 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_49 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_50 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_51 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_52 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_53 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_54 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_55 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_56 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_57 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_58 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_59 <|
  hr
private theorem pcp003_ev6_s0_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      6 48 1 6144 128
      1163 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      6 48 1 6144 128
      264 32 (pcp003_ev6_s0_boxes_c1 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_60 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_61 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_62 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_63 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_64 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_65 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_66 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_67 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_68 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_69 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_70 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_71 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_72 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_73 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_74 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_75 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_76 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_77 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_78 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_79 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_80 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_81 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_82 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_83 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_84 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_85 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_86 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_87 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_88 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_89 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_90 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_91 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_92 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_93 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_94 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_95 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_96 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_97 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_98 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_99 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_100 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_101 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_102 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_103 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_104 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_105 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_106 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_107 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_108 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_109 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_110 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_111 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_112 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_113 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_114 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_115 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_116 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_117 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_118 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_119 <|
  hr
private theorem pcp003_ev6_s0_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      6 48 1 6144 128
      1314 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      6 48 1 6144 128
      1163 128 (pcp003_ev6_s0_boxes_c2 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_120 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_121 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_122 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_123 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_124 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_125 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_126 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_127 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_128 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_129 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_130 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_131 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_132 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_133 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_134 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_135 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_136 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_137 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_138 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_139 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_140 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_141 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_142 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_143 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_144 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_145 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_146 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_147 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_148 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_149 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_150 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_151 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_152 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_153 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_154 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_155 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_156 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_157 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_158 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_159 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_160 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_161 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_162 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_163 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_164 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_165 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_166 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_167 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_168 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_169 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_170 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_171 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_172 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_173 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_174 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_175 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_176 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_177 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_178 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_179 <|
  hr
private theorem pcp003_ev6_s0_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      6 48 1 6144 128
      1623 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      6 48 1 6144 128
      1314 128 (pcp003_ev6_s0_boxes_c3 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_180 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_181 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_182 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_183 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_184 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_185 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_186 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_187 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_188 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_189 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_190 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_191 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_192 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_193 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_194 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_195 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_196 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_197 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_198 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_199 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_200 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_201 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_202 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_203 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_204 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_205 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_206 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_207 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_208 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_209 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_210 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_211 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_212 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_213 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_214 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_215 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_216 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_217 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_218 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_219 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_220 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_221 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_222 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_223 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_224 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_225 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_226 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_227 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_228 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_229 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_230 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_231 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_232 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_233 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_234 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_235 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_236 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_237 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_238 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_239 <|
  hr
private theorem pcp003_ev6_s0_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      6 48 1 6144 128
      3959 128 rest = true) :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      6 48 1 6144 128
      1623 128 (pcp003_ev6_s0_boxes_c4 ++ rest) = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_240 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_241 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_242 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_243 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_244 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_245 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_246 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_247 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_248 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_249 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_250 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_251 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_252 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_253 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_254 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_255 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_256 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_257 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_258 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_259 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_260 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_261 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_262 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_263 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_264 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_265 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_266 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_267 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_268 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_269 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_270 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_271 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_272 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_273 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_274 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_275 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_276 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_277 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_278 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_279 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_280 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_281 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_282 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_283 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_284 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_285 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_286 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_287 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_288 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_289 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_290 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_291 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_292 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_293 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_294 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_295 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_296 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_297 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_298 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_299 <|
  hr
private theorem pcp003_ev6_s0_ok_last :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      6 48 1 6144 128
      3959 128 pcp003_ev6_s0_boxes_c5 = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_300 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_301 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_302 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_303 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_304 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_305 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_306 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_307 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_308 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_309 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_310 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_311 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_312 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_313 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_314 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_315 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp003_ev6_s0_316 <|
  checkEvenSegFast_nil (by decide)
theorem pcp003_ev6_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp003_m11 pcp003_m12 pcp003_m22
      pcp003_m11Col pcp003_m12Col pcp003_m22Col
      pcp003_hsI pcp003_hσI pcp003_heI
      6 48 1 6144 128
      3584 512 pcp003_ev6_s0_boxes = true :=
  pcp003_ev6_s0_ok_s0 <|
  pcp003_ev6_s0_ok_s1 <|
  pcp003_ev6_s0_ok_s2 <|
  pcp003_ev6_s0_ok_s3 <|
  pcp003_ev6_s0_ok_s4 <|
  pcp003_ev6_s0_ok_last

theorem pcp003_ev6_s0 :
    OnRect 5170 5177 13990 13994 10000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 6
        3584 512 6144 128) :=
  pcp003_evenSeg 6 3584 512 (by decide) 6144 128 (by decide)
    pcp003_ev6_s0_boxes rfl pcp003_ev6_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
