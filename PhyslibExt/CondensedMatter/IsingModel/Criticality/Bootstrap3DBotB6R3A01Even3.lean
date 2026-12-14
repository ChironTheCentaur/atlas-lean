/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A01Core

/-!
# Mixed Even Chunk 3 for `[0.517,0.51735]x[1.39825,1.3985]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6r3a_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_01_ev6_0 :
    b6r3a_01_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_1 :
    b6r3a_01_evBoxOk 6 ⟨1793, 1795, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_2 :
    b6r3a_01_evBoxOk 6 ⟨1795, 1796, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_3 :
    b6r3a_01_evBoxOk 6 ⟨1796, 1797, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_4 :
    b6r3a_01_evBoxOk 6 ⟨1797, 1798, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_5 :
    b6r3a_01_evBoxOk 6 ⟨1798, 1799, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_6 :
    b6r3a_01_evBoxOk 6 ⟨1799, 1800, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_7 :
    b6r3a_01_evBoxOk 6 ⟨1800, 1801, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_8 :
    b6r3a_01_evBoxOk 6 ⟨1801, 1802, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_9 :
    b6r3a_01_evBoxOk 6 ⟨1802, 1803, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_10 :
    b6r3a_01_evBoxOk 6 ⟨1803, 1804, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_11 :
    b6r3a_01_evBoxOk 6 ⟨902, 903, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_12 :
    b6r3a_01_evBoxOk 6 ⟨903, 904, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_13 :
    b6r3a_01_evBoxOk 6 ⟨904, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_14 :
    b6r3a_01_evBoxOk 6 ⟨905, 906, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_15 :
    b6r3a_01_evBoxOk 6 ⟨453, 454, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_16 :
    b6r3a_01_evBoxOk 6 ⟨454, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_17 :
    b6r3a_01_evBoxOk 6 ⟨455, 456, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_18 :
    b6r3a_01_evBoxOk 6 ⟨456, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_19 :
    b6r3a_01_evBoxOk 6 ⟨457, 458, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_20 :
    b6r3a_01_evBoxOk 6 ⟨458, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_21 :
    b6r3a_01_evBoxOk 6 ⟨459, 460, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_22 :
    b6r3a_01_evBoxOk 6 ⟨230, 231, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_23 :
    b6r3a_01_evBoxOk 6 ⟨231, 232, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_24 :
    b6r3a_01_evBoxOk 6 ⟨232, 233, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_25 :
    b6r3a_01_evBoxOk 6 ⟨233, 234, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_26 :
    b6r3a_01_evBoxOk 6 ⟨234, 235, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_27 :
    b6r3a_01_evBoxOk 6 ⟨235, 236, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_28 :
    b6r3a_01_evBoxOk 6 ⟨236, 237, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_29 :
    b6r3a_01_evBoxOk 6 ⟨237, 238, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_30 :
    b6r3a_01_evBoxOk 6 ⟨238, 239, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_31 :
    b6r3a_01_evBoxOk 6 ⟨239, 240, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_32 :
    b6r3a_01_evBoxOk 6 ⟨240, 241, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_33 :
    b6r3a_01_evBoxOk 6 ⟨241, 242, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_34 :
    b6r3a_01_evBoxOk 6 ⟨242, 243, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_35 :
    b6r3a_01_evBoxOk 6 ⟨243, 244, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_36 :
    b6r3a_01_evBoxOk 6 ⟨244, 245, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_37 :
    b6r3a_01_evBoxOk 6 ⟨245, 246, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_38 :
    b6r3a_01_evBoxOk 6 ⟨246, 247, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_39 :
    b6r3a_01_evBoxOk 6 ⟨247, 248, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_40 :
    b6r3a_01_evBoxOk 6 ⟨248, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_41 :
    b6r3a_01_evBoxOk 6 ⟨249, 250, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_42 :
    b6r3a_01_evBoxOk 6 ⟨250, 251, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_43 :
    b6r3a_01_evBoxOk 6 ⟨251, 252, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_44 :
    b6r3a_01_evBoxOk 6 ⟨252, 253, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_45 :
    b6r3a_01_evBoxOk 6 ⟨253, 254, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_46 :
    b6r3a_01_evBoxOk 6 ⟨254, 255, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_47 :
    b6r3a_01_evBoxOk 6 ⟨255, 256, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_48 :
    b6r3a_01_evBoxOk 6 ⟨256, 257, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_49 :
    b6r3a_01_evBoxOk 6 ⟨257, 258, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_50 :
    b6r3a_01_evBoxOk 6 ⟨258, 259, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_51 :
    b6r3a_01_evBoxOk 6 ⟨259, 260, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_52 :
    b6r3a_01_evBoxOk 6 ⟨260, 261, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_53 :
    b6r3a_01_evBoxOk 6 ⟨261, 262, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_54 :
    b6r3a_01_evBoxOk 6 ⟨262, 263, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_55 :
    b6r3a_01_evBoxOk 6 ⟨263, 264, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_56 :
    b6r3a_01_evBoxOk 6 ⟨528, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_57 :
    b6r3a_01_evBoxOk 6 ⟨529, 530, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_58 :
    b6r3a_01_evBoxOk 6 ⟨530, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_59 :
    b6r3a_01_evBoxOk 6 ⟨531, 532, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_60 :
    b6r3a_01_evBoxOk 6 ⟨532, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_61 :
    b6r3a_01_evBoxOk 6 ⟨533, 534, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_62 :
    b6r3a_01_evBoxOk 6 ⟨534, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_63 :
    b6r3a_01_evBoxOk 6 ⟨535, 536, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_64 :
    b6r3a_01_evBoxOk 6 ⟨536, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_65 :
    b6r3a_01_evBoxOk 6 ⟨537, 538, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_66 :
    b6r3a_01_evBoxOk 6 ⟨538, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_67 :
    b6r3a_01_evBoxOk 6 ⟨539, 540, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_68 :
    b6r3a_01_evBoxOk 6 ⟨540, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_69 :
    b6r3a_01_evBoxOk 6 ⟨541, 542, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_70 :
    b6r3a_01_evBoxOk 6 ⟨542, 543, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_71 :
    b6r3a_01_evBoxOk 6 ⟨543, 544, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_72 :
    b6r3a_01_evBoxOk 6 ⟨544, 545, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_73 :
    b6r3a_01_evBoxOk 6 ⟨545, 546, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_74 :
    b6r3a_01_evBoxOk 6 ⟨1092, 1093, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_75 :
    b6r3a_01_evBoxOk 6 ⟨1093, 1094, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_76 :
    b6r3a_01_evBoxOk 6 ⟨1094, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_77 :
    b6r3a_01_evBoxOk 6 ⟨1095, 1096, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_78 :
    b6r3a_01_evBoxOk 6 ⟨1096, 1097, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_79 :
    b6r3a_01_evBoxOk 6 ⟨1097, 1098, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_80 :
    b6r3a_01_evBoxOk 6 ⟨1098, 1099, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_81 :
    b6r3a_01_evBoxOk 6 ⟨1099, 1100, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_82 :
    b6r3a_01_evBoxOk 6 ⟨1100, 1101, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_83 :
    b6r3a_01_evBoxOk 6 ⟨1101, 1102, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_84 :
    b6r3a_01_evBoxOk 6 ⟨1102, 1103, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_85 :
    b6r3a_01_evBoxOk 6 ⟨1103, 1104, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_86 :
    b6r3a_01_evBoxOk 6 ⟨1104, 1105, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_87 :
    b6r3a_01_evBoxOk 6 ⟨1105, 1106, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_88 :
    b6r3a_01_evBoxOk 6 ⟨1106, 1107, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_89 :
    b6r3a_01_evBoxOk 6 ⟨1107, 1108, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_90 :
    b6r3a_01_evBoxOk 6 ⟨1108, 1109, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_91 :
    b6r3a_01_evBoxOk 6 ⟨1109, 1110, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_92 :
    b6r3a_01_evBoxOk 6 ⟨1110, 1111, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_93 :
    b6r3a_01_evBoxOk 6 ⟨1111, 1113, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_94 :
    b6r3a_01_evBoxOk 6 ⟨1113, 1115, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_95 :
    b6r3a_01_evBoxOk 6 ⟨1115, 1117, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_96 :
    b6r3a_01_evBoxOk 6 ⟨1117, 1119, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_97 :
    b6r3a_01_evBoxOk 6 ⟨1119, 1121, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_98 :
    b6r3a_01_evBoxOk 6 ⟨1121, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_99 :
    b6r3a_01_evBoxOk 6 ⟨1123, 1125, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_100 :
    b6r3a_01_evBoxOk 6 ⟨1125, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_101 :
    b6r3a_01_evBoxOk 6 ⟨1127, 1129, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_102 :
    b6r3a_01_evBoxOk 6 ⟨1129, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_103 :
    b6r3a_01_evBoxOk 6 ⟨1131, 1133, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_104 :
    b6r3a_01_evBoxOk 6 ⟨1133, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_105 :
    b6r3a_01_evBoxOk 6 ⟨1135, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_106 :
    b6r3a_01_evBoxOk 6 ⟨1137, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_107 :
    b6r3a_01_evBoxOk 6 ⟨1139, 1143, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_108 :
    b6r3a_01_evBoxOk 6 ⟨1143, 1147, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_109 :
    b6r3a_01_evBoxOk 6 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_110 :
    b6r3a_01_evBoxOk 6 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_111 :
    b6r3a_01_evBoxOk 6 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_112 :
    b6r3a_01_evBoxOk 6 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_113 :
    b6r3a_01_evBoxOk 6 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_114 :
    b6r3a_01_evBoxOk 6 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_115 :
    b6r3a_01_evBoxOk 6 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_116 :
    b6r3a_01_evBoxOk 6 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_117 :
    b6r3a_01_evBoxOk 6 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_118 :
    b6r3a_01_evBoxOk 6 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_119 :
    b6r3a_01_evBoxOk 6 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_120 :
    b6r3a_01_evBoxOk 6 ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_121 :
    b6r3a_01_evBoxOk 6 ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_122 :
    b6r3a_01_evBoxOk 6 ⟨1199, 1203, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_123 :
    b6r3a_01_evBoxOk 6 ⟨1203, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_124 :
    b6r3a_01_evBoxOk 6 ⟨1207, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_125 :
    b6r3a_01_evBoxOk 6 ⟨1211, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_126 :
    b6r3a_01_evBoxOk 6 ⟨1215, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_127 :
    b6r3a_01_evBoxOk 6 ⟨1219, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_128 :
    b6r3a_01_evBoxOk 6 ⟨1223, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_129 :
    b6r3a_01_evBoxOk 6 ⟨1227, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_130 :
    b6r3a_01_evBoxOk 6 ⟨1231, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_131 :
    b6r3a_01_evBoxOk 6 ⟨1235, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_132 :
    b6r3a_01_evBoxOk 6 ⟨1239, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_133 :
    b6r3a_01_evBoxOk 6 ⟨1243, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_134 :
    b6r3a_01_evBoxOk 6 ⟨1247, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_135 :
    b6r3a_01_evBoxOk 6 ⟨1251, 1255, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_136 :
    b6r3a_01_evBoxOk 6 ⟨1255, 1257, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_137 :
    b6r3a_01_evBoxOk 6 ⟨1257, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_138 :
    b6r3a_01_evBoxOk 6 ⟨1259, 1261, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_139 :
    b6r3a_01_evBoxOk 6 ⟨1261, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_140 :
    b6r3a_01_evBoxOk 6 ⟨1263, 1265, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_141 :
    b6r3a_01_evBoxOk 6 ⟨1265, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_142 :
    b6r3a_01_evBoxOk 6 ⟨1267, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_143 :
    b6r3a_01_evBoxOk 6 ⟨1269, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_144 :
    b6r3a_01_evBoxOk 6 ⟨1271, 1273, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_145 :
    b6r3a_01_evBoxOk 6 ⟨1273, 1275, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_146 :
    b6r3a_01_evBoxOk 6 ⟨1275, 1277, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_147 :
    b6r3a_01_evBoxOk 6 ⟨1277, 1279, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_148 :
    b6r3a_01_evBoxOk 6 ⟨1279, 1281, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_149 :
    b6r3a_01_evBoxOk 6 ⟨1281, 1282, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_150 :
    b6r3a_01_evBoxOk 6 ⟨1282, 1283, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_151 :
    b6r3a_01_evBoxOk 6 ⟨1283, 1284, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_152 :
    b6r3a_01_evBoxOk 6 ⟨1284, 1285, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_153 :
    b6r3a_01_evBoxOk 6 ⟨1285, 1286, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_154 :
    b6r3a_01_evBoxOk 6 ⟨1286, 1287, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_155 :
    b6r3a_01_evBoxOk 6 ⟨1287, 1288, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_156 :
    b6r3a_01_evBoxOk 6 ⟨1288, 1289, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_157 :
    b6r3a_01_evBoxOk 6 ⟨1289, 1290, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_158 :
    b6r3a_01_evBoxOk 6 ⟨1290, 1291, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_159 :
    b6r3a_01_evBoxOk 6 ⟨1291, 1292, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_160 :
    b6r3a_01_evBoxOk 6 ⟨1292, 1293, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_161 :
    b6r3a_01_evBoxOk 6 ⟨1293, 1294, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_162 :
    b6r3a_01_evBoxOk 6 ⟨1294, 1295, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_163 :
    b6r3a_01_evBoxOk 6 ⟨1295, 1296, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_164 :
    b6r3a_01_evBoxOk 6 ⟨1296, 1297, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_165 :
    b6r3a_01_evBoxOk 6 ⟨1297, 1298, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_166 :
    b6r3a_01_evBoxOk 6 ⟨1298, 1299, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_167 :
    b6r3a_01_evBoxOk 6 ⟨1299, 1300, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_168 :
    b6r3a_01_evBoxOk 6 ⟨1300, 1301, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_169 :
    b6r3a_01_evBoxOk 6 ⟨1301, 1302, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_170 :
    b6r3a_01_evBoxOk 6 ⟨1302, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_171 :
    b6r3a_01_evBoxOk 6 ⟨1303, 1305, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_172 :
    b6r3a_01_evBoxOk 6 ⟨1305, 1307, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_173 :
    b6r3a_01_evBoxOk 6 ⟨1307, 1309, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_174 :
    b6r3a_01_evBoxOk 6 ⟨1309, 1311, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_175 :
    b6r3a_01_evBoxOk 6 ⟨1311, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_176 :
    b6r3a_01_evBoxOk 6 ⟨1313, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_177 :
    b6r3a_01_evBoxOk 6 ⟨1315, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_178 :
    b6r3a_01_evBoxOk 6 ⟨1317, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_179 :
    b6r3a_01_evBoxOk 6 ⟨1319, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_180 :
    b6r3a_01_evBoxOk 6 ⟨1321, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_181 :
    b6r3a_01_evBoxOk 6 ⟨1323, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_182 :
    b6r3a_01_evBoxOk 6 ⟨1325, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_183 :
    b6r3a_01_evBoxOk 6 ⟨1327, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_184 :
    b6r3a_01_evBoxOk 6 ⟨1329, 1333, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_185 :
    b6r3a_01_evBoxOk 6 ⟨1333, 1337, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_186 :
    b6r3a_01_evBoxOk 6 ⟨1337, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_187 :
    b6r3a_01_evBoxOk 6 ⟨1341, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_188 :
    b6r3a_01_evBoxOk 6 ⟨1345, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_189 :
    b6r3a_01_evBoxOk 6 ⟨1349, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_190 :
    b6r3a_01_evBoxOk 6 ⟨1353, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_191 :
    b6r3a_01_evBoxOk 6 ⟨1357, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_192 :
    b6r3a_01_evBoxOk 6 ⟨1361, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_193 :
    b6r3a_01_evBoxOk 6 ⟨1365, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_194 :
    b6r3a_01_evBoxOk 6 ⟨1369, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_195 :
    b6r3a_01_evBoxOk 6 ⟨1373, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_196 :
    b6r3a_01_evBoxOk 6 ⟨1377, 1381, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_197 :
    b6r3a_01_evBoxOk 6 ⟨1381, 1385, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_198 :
    b6r3a_01_evBoxOk 6 ⟨1385, 1389, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_199 :
    b6r3a_01_evBoxOk 6 ⟨1389, 1393, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_200 :
    b6r3a_01_evBoxOk 6 ⟨1393, 1397, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_201 :
    b6r3a_01_evBoxOk 6 ⟨1397, 1401, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_202 :
    b6r3a_01_evBoxOk 6 ⟨1401, 1405, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_203 :
    b6r3a_01_evBoxOk 6 ⟨1405, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_204 :
    b6r3a_01_evBoxOk 6 ⟨1413, 1421, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_205 :
    b6r3a_01_evBoxOk 6 ⟨1421, 1429, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_206 :
    b6r3a_01_evBoxOk 6 ⟨1429, 1437, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_207 :
    b6r3a_01_evBoxOk 6 ⟨1437, 1445, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_208 :
    b6r3a_01_evBoxOk 6 ⟨1445, 1453, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_209 :
    b6r3a_01_evBoxOk 6 ⟨1453, 1461, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_210 :
    b6r3a_01_evBoxOk 6 ⟨1461, 1469, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_211 :
    b6r3a_01_evBoxOk 6 ⟨1469, 1477, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_212 :
    b6r3a_01_evBoxOk 6 ⟨1477, 1485, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_213 :
    b6r3a_01_evBoxOk 6 ⟨1485, 1493, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_214 :
    b6r3a_01_evBoxOk 6 ⟨1493, 1501, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_215 :
    b6r3a_01_evBoxOk 6 ⟨1501, 1509, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_216 :
    b6r3a_01_evBoxOk 6 ⟨1509, 1517, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_217 :
    b6r3a_01_evBoxOk 6 ⟨1517, 1525, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_218 :
    b6r3a_01_evBoxOk 6 ⟨1525, 1533, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_219 :
    b6r3a_01_evBoxOk 6 ⟨1533, 1541, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_220 :
    b6r3a_01_evBoxOk 6 ⟨1541, 1549, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_221 :
    b6r3a_01_evBoxOk 6 ⟨1549, 1557, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_222 :
    b6r3a_01_evBoxOk 6 ⟨1557, 1565, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_223 :
    b6r3a_01_evBoxOk 6 ⟨1565, 1573, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_224 :
    b6r3a_01_evBoxOk 6 ⟨1573, 1581, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_225 :
    b6r3a_01_evBoxOk 6 ⟨1581, 1589, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_226 :
    b6r3a_01_evBoxOk 6 ⟨1589, 1597, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_227 :
    b6r3a_01_evBoxOk 6 ⟨1597, 1605, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_228 :
    b6r3a_01_evBoxOk 6 ⟨1605, 1613, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_229 :
    b6r3a_01_evBoxOk 6 ⟨1613, 1621, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_230 :
    b6r3a_01_evBoxOk 6 ⟨1621, 1629, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_231 :
    b6r3a_01_evBoxOk 6 ⟨1629, 1637, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_232 :
    b6r3a_01_evBoxOk 6 ⟨1637, 1645, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_233 :
    b6r3a_01_evBoxOk 6 ⟨1645, 1653, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_234 :
    b6r3a_01_evBoxOk 6 ⟨1653, 1661, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_235 :
    b6r3a_01_evBoxOk 6 ⟨1661, 1669, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_236 :
    b6r3a_01_evBoxOk 6 ⟨1669, 1685, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_237 :
    b6r3a_01_evBoxOk 6 ⟨1685, 1701, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_238 :
    b6r3a_01_evBoxOk 6 ⟨1701, 1717, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_239 :
    b6r3a_01_evBoxOk 6 ⟨1717, 1733, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_240 :
    b6r3a_01_evBoxOk 6 ⟨1733, 1749, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_241 :
    b6r3a_01_evBoxOk 6 ⟨1749, 1765, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_242 :
    b6r3a_01_evBoxOk 6 ⟨1765, 1781, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_243 :
    b6r3a_01_evBoxOk 6 ⟨1781, 1797, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_244 :
    b6r3a_01_evBoxOk 6 ⟨1797, 1813, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_245 :
    b6r3a_01_evBoxOk 6 ⟨1813, 1829, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_246 :
    b6r3a_01_evBoxOk 6 ⟨1829, 1845, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_247 :
    b6r3a_01_evBoxOk 6 ⟨1845, 1861, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_248 :
    b6r3a_01_evBoxOk 6 ⟨1861, 1877, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_249 :
    b6r3a_01_evBoxOk 6 ⟨1877, 1893, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_250 :
    b6r3a_01_evBoxOk 6 ⟨1893, 1909, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_251 :
    b6r3a_01_evBoxOk 6 ⟨1909, 1925, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_252 :
    b6r3a_01_evBoxOk 6 ⟨1925, 1941, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_253 :
    b6r3a_01_evBoxOk 6 ⟨1941, 1957, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_254 :
    b6r3a_01_evBoxOk 6 ⟨1957, 1973, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_255 :
    b6r3a_01_evBoxOk 6 ⟨1973, 1989, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_256 :
    b6r3a_01_evBoxOk 6 ⟨1989, 2005, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_257 :
    b6r3a_01_evBoxOk 6 ⟨2005, 2021, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_258 :
    b6r3a_01_evBoxOk 6 ⟨2021, 2037, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_259 :
    b6r3a_01_evBoxOk 6 ⟨2037, 2053, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_260 :
    b6r3a_01_evBoxOk 6 ⟨2053, 2069, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_261 :
    b6r3a_01_evBoxOk 6 ⟨2069, 2101, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_262 :
    b6r3a_01_evBoxOk 6 ⟨2101, 2133, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_263 :
    b6r3a_01_evBoxOk 6 ⟨2133, 2165, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_264 :
    b6r3a_01_evBoxOk 6 ⟨2165, 2197, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_265 :
    b6r3a_01_evBoxOk 6 ⟨2197, 2229, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_266 :
    b6r3a_01_evBoxOk 6 ⟨2229, 2261, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_267 :
    b6r3a_01_evBoxOk 6 ⟨2261, 2293, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_268 :
    b6r3a_01_evBoxOk 6 ⟨2293, 2325, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_269 :
    b6r3a_01_evBoxOk 6 ⟨2325, 2357, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_270 :
    b6r3a_01_evBoxOk 6 ⟨2357, 2389, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_271 :
    b6r3a_01_evBoxOk 6 ⟨2389, 2421, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_272 :
    b6r3a_01_evBoxOk 6 ⟨2421, 2453, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_273 :
    b6r3a_01_evBoxOk 6 ⟨2453, 2485, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_274 :
    b6r3a_01_evBoxOk 6 ⟨2485, 2517, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_275 :
    b6r3a_01_evBoxOk 6 ⟨2517, 2549, 128, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_276 :
    b6r3a_01_evBoxOk 6 ⟨2549, 2581, 128, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_277 :
    b6r3a_01_evBoxOk 6 ⟨2581, 2613, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_278 :
    b6r3a_01_evBoxOk 6 ⟨2613, 2645, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_279 :
    b6r3a_01_evBoxOk 6 ⟨2645, 2709, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_280 :
    b6r3a_01_evBoxOk 6 ⟨2709, 2773, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_281 :
    b6r3a_01_evBoxOk 6 ⟨2773, 2837, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_282 :
    b6r3a_01_evBoxOk 6 ⟨2837, 2901, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_283 :
    b6r3a_01_evBoxOk 6 ⟨2901, 2965, 128, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_284 :
    b6r3a_01_evBoxOk 6 ⟨2965, 3029, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_285 :
    b6r3a_01_evBoxOk 6 ⟨3029, 3093, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_286 :
    b6r3a_01_evBoxOk 6 ⟨3093, 3157, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_287 :
    b6r3a_01_evBoxOk 6 ⟨3157, 3221, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_288 :
    b6r3a_01_evBoxOk 6 ⟨3221, 3285, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_289 :
    b6r3a_01_evBoxOk 6 ⟨3285, 3349, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_290 :
    b6r3a_01_evBoxOk 6 ⟨3349, 3413, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_291 :
    b6r3a_01_evBoxOk 6 ⟨3413, 3477, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_292 :
    b6r3a_01_evBoxOk 6 ⟨3477, 3541, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_293 :
    b6r3a_01_evBoxOk 6 ⟨3541, 3605, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_294 :
    b6r3a_01_evBoxOk 6 ⟨3605, 3669, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_295 :
    b6r3a_01_evBoxOk 6 ⟨3669, 3733, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_296 :
    b6r3a_01_evBoxOk 6 ⟨3733, 3797, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_297 :
    b6r3a_01_evBoxOk 6 ⟨3797, 3861, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_298 :
    b6r3a_01_evBoxOk 6 ⟨3861, 3989, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_299 :
    b6r3a_01_evBoxOk 6 ⟨3989, 4117, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_300 :
    b6r3a_01_evBoxOk 6 ⟨4117, 4245, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_301 :
    b6r3a_01_evBoxOk 6 ⟨4245, 4373, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_302 :
    b6r3a_01_evBoxOk 6 ⟨4373, 4501, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_303 :
    b6r3a_01_evBoxOk 6 ⟨4501, 4629, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_304 :
    b6r3a_01_evBoxOk 6 ⟨4629, 4757, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_305 :
    b6r3a_01_evBoxOk 6 ⟨4757, 4885, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_306 :
    b6r3a_01_evBoxOk 6 ⟨4885, 5013, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_307 :
    b6r3a_01_evBoxOk 6 ⟨5013, 5141, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_308 :
    b6r3a_01_evBoxOk 6 ⟨5141, 5269, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_309 :
    b6r3a_01_evBoxOk 6 ⟨5269, 5397, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_310 :
    b6r3a_01_evBoxOk 6 ⟨5397, 5525, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_311 :
    b6r3a_01_evBoxOk 6 ⟨5525, 5653, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_312 :
    b6r3a_01_evBoxOk 6 ⟨5653, 5781, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_313 :
    b6r3a_01_evBoxOk 6 ⟨5781, 5909, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_314 :
    b6r3a_01_evBoxOk 6 ⟨11818, 12053, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_315 :
    b6r3a_01_evBoxOk 6 ⟨12053, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_01_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      6 48 1
      532 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      6 48 1
      7 1 (b6r3a_01_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_59 <|
  hr
private theorem b6r3a_01_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      6 48 1
      1191 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      6 48 1
      532 64 (b6r3a_01_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_119 <|
  hr
private theorem b6r3a_01_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      6 48 1
      1321 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      6 48 1
      1191 128 (b6r3a_01_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_179 <|
  hr
private theorem b6r3a_01_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      6 48 1
      1733 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      6 48 1
      1321 128 (b6r3a_01_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_239 <|
  hr
private theorem b6r3a_01_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      6 48 1
      4117 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      6 48 1
      1733 128 (b6r3a_01_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_299 <|
  hr
private theorem b6r3a_01_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      6 48 1
      4117 128 b6r3a_01_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_01_ev6_315 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r3a_01_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_01_m11 b6r3a_01_m12 b6r3a_01_m22
      b6r3a_01_m11Col b6r3a_01_m12Col b6r3a_01_m22Col
      b6r3a_01_hsI b6r3a_01_hσI b6r3a_01_heI
      6 48 1
      7 1 b6r3a_01_ev6_boxes = true :=
  b6r3a_01_ev6_ok_s0 <|
  b6r3a_01_ev6_ok_s1 <|
  b6r3a_01_ev6_ok_s2 <|
  b6r3a_01_ev6_ok_s3 <|
  b6r3a_01_ev6_ok_s4 <|
  b6r3a_01_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
