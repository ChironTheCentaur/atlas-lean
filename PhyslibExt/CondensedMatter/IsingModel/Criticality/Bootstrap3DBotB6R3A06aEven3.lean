/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A06aCore

/-!
# Mixed Even Chunk 3 for `[0.51735,0.517525]x[1.3985,1.39875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6r3a_06a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_06a_ev6_0 :
    b6r3a_06a_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_1 :
    b6r3a_06a_evBoxOk 6 ⟨1793, 1795, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_2 :
    b6r3a_06a_evBoxOk 6 ⟨1795, 1796, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_3 :
    b6r3a_06a_evBoxOk 6 ⟨1796, 1797, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_4 :
    b6r3a_06a_evBoxOk 6 ⟨1797, 1798, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_5 :
    b6r3a_06a_evBoxOk 6 ⟨1798, 1799, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_6 :
    b6r3a_06a_evBoxOk 6 ⟨1799, 1800, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_7 :
    b6r3a_06a_evBoxOk 6 ⟨1800, 1801, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_8 :
    b6r3a_06a_evBoxOk 6 ⟨1801, 1802, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_9 :
    b6r3a_06a_evBoxOk 6 ⟨1802, 1803, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_10 :
    b6r3a_06a_evBoxOk 6 ⟨1803, 1804, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_11 :
    b6r3a_06a_evBoxOk 6 ⟨902, 903, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_12 :
    b6r3a_06a_evBoxOk 6 ⟨903, 904, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_13 :
    b6r3a_06a_evBoxOk 6 ⟨904, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_14 :
    b6r3a_06a_evBoxOk 6 ⟨905, 906, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_15 :
    b6r3a_06a_evBoxOk 6 ⟨453, 454, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_16 :
    b6r3a_06a_evBoxOk 6 ⟨454, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_17 :
    b6r3a_06a_evBoxOk 6 ⟨455, 456, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_18 :
    b6r3a_06a_evBoxOk 6 ⟨456, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_19 :
    b6r3a_06a_evBoxOk 6 ⟨457, 458, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_20 :
    b6r3a_06a_evBoxOk 6 ⟨458, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_21 :
    b6r3a_06a_evBoxOk 6 ⟨459, 460, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_22 :
    b6r3a_06a_evBoxOk 6 ⟨230, 231, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_23 :
    b6r3a_06a_evBoxOk 6 ⟨231, 232, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_24 :
    b6r3a_06a_evBoxOk 6 ⟨232, 233, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_25 :
    b6r3a_06a_evBoxOk 6 ⟨233, 234, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_26 :
    b6r3a_06a_evBoxOk 6 ⟨234, 235, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_27 :
    b6r3a_06a_evBoxOk 6 ⟨235, 236, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_28 :
    b6r3a_06a_evBoxOk 6 ⟨236, 237, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_29 :
    b6r3a_06a_evBoxOk 6 ⟨237, 238, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_30 :
    b6r3a_06a_evBoxOk 6 ⟨238, 239, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_31 :
    b6r3a_06a_evBoxOk 6 ⟨239, 240, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_32 :
    b6r3a_06a_evBoxOk 6 ⟨240, 241, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_33 :
    b6r3a_06a_evBoxOk 6 ⟨241, 242, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_34 :
    b6r3a_06a_evBoxOk 6 ⟨242, 243, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_35 :
    b6r3a_06a_evBoxOk 6 ⟨243, 244, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_36 :
    b6r3a_06a_evBoxOk 6 ⟨244, 245, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_37 :
    b6r3a_06a_evBoxOk 6 ⟨245, 246, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_38 :
    b6r3a_06a_evBoxOk 6 ⟨246, 247, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_39 :
    b6r3a_06a_evBoxOk 6 ⟨247, 248, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_40 :
    b6r3a_06a_evBoxOk 6 ⟨248, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_41 :
    b6r3a_06a_evBoxOk 6 ⟨249, 250, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_42 :
    b6r3a_06a_evBoxOk 6 ⟨250, 251, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_43 :
    b6r3a_06a_evBoxOk 6 ⟨251, 252, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_44 :
    b6r3a_06a_evBoxOk 6 ⟨252, 253, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_45 :
    b6r3a_06a_evBoxOk 6 ⟨253, 254, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_46 :
    b6r3a_06a_evBoxOk 6 ⟨254, 255, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_47 :
    b6r3a_06a_evBoxOk 6 ⟨255, 256, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_48 :
    b6r3a_06a_evBoxOk 6 ⟨256, 257, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_49 :
    b6r3a_06a_evBoxOk 6 ⟨257, 258, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_50 :
    b6r3a_06a_evBoxOk 6 ⟨258, 259, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_51 :
    b6r3a_06a_evBoxOk 6 ⟨259, 260, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_52 :
    b6r3a_06a_evBoxOk 6 ⟨260, 261, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_53 :
    b6r3a_06a_evBoxOk 6 ⟨261, 262, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_54 :
    b6r3a_06a_evBoxOk 6 ⟨262, 263, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_55 :
    b6r3a_06a_evBoxOk 6 ⟨263, 264, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_56 :
    b6r3a_06a_evBoxOk 6 ⟨528, 529, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_57 :
    b6r3a_06a_evBoxOk 6 ⟨529, 530, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_58 :
    b6r3a_06a_evBoxOk 6 ⟨530, 531, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_59 :
    b6r3a_06a_evBoxOk 6 ⟨531, 532, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_60 :
    b6r3a_06a_evBoxOk 6 ⟨532, 533, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_61 :
    b6r3a_06a_evBoxOk 6 ⟨533, 534, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_62 :
    b6r3a_06a_evBoxOk 6 ⟨534, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_63 :
    b6r3a_06a_evBoxOk 6 ⟨535, 536, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_64 :
    b6r3a_06a_evBoxOk 6 ⟨536, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_65 :
    b6r3a_06a_evBoxOk 6 ⟨537, 538, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_66 :
    b6r3a_06a_evBoxOk 6 ⟨538, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_67 :
    b6r3a_06a_evBoxOk 6 ⟨539, 540, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_68 :
    b6r3a_06a_evBoxOk 6 ⟨540, 541, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_69 :
    b6r3a_06a_evBoxOk 6 ⟨541, 542, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_70 :
    b6r3a_06a_evBoxOk 6 ⟨542, 543, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_71 :
    b6r3a_06a_evBoxOk 6 ⟨543, 544, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_72 :
    b6r3a_06a_evBoxOk 6 ⟨544, 545, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_73 :
    b6r3a_06a_evBoxOk 6 ⟨1090, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_74 :
    b6r3a_06a_evBoxOk 6 ⟨1091, 1092, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_75 :
    b6r3a_06a_evBoxOk 6 ⟨1092, 1093, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_76 :
    b6r3a_06a_evBoxOk 6 ⟨1093, 1094, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_77 :
    b6r3a_06a_evBoxOk 6 ⟨1094, 1095, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_78 :
    b6r3a_06a_evBoxOk 6 ⟨1095, 1096, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_79 :
    b6r3a_06a_evBoxOk 6 ⟨1096, 1097, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_80 :
    b6r3a_06a_evBoxOk 6 ⟨1097, 1098, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_81 :
    b6r3a_06a_evBoxOk 6 ⟨1098, 1099, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_82 :
    b6r3a_06a_evBoxOk 6 ⟨1099, 1100, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_83 :
    b6r3a_06a_evBoxOk 6 ⟨1100, 1101, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_84 :
    b6r3a_06a_evBoxOk 6 ⟨1101, 1102, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_85 :
    b6r3a_06a_evBoxOk 6 ⟨1102, 1103, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_86 :
    b6r3a_06a_evBoxOk 6 ⟨1103, 1104, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_87 :
    b6r3a_06a_evBoxOk 6 ⟨1104, 1105, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_88 :
    b6r3a_06a_evBoxOk 6 ⟨1105, 1106, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_89 :
    b6r3a_06a_evBoxOk 6 ⟨1106, 1107, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_90 :
    b6r3a_06a_evBoxOk 6 ⟨1107, 1108, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_91 :
    b6r3a_06a_evBoxOk 6 ⟨1108, 1109, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_92 :
    b6r3a_06a_evBoxOk 6 ⟨1109, 1110, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_93 :
    b6r3a_06a_evBoxOk 6 ⟨1110, 1111, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_94 :
    b6r3a_06a_evBoxOk 6 ⟨1111, 1112, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_95 :
    b6r3a_06a_evBoxOk 6 ⟨1112, 1113, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_96 :
    b6r3a_06a_evBoxOk 6 ⟨1113, 1115, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_97 :
    b6r3a_06a_evBoxOk 6 ⟨1115, 1117, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_98 :
    b6r3a_06a_evBoxOk 6 ⟨1117, 1119, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_99 :
    b6r3a_06a_evBoxOk 6 ⟨1119, 1121, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_100 :
    b6r3a_06a_evBoxOk 6 ⟨1121, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_101 :
    b6r3a_06a_evBoxOk 6 ⟨1123, 1125, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_102 :
    b6r3a_06a_evBoxOk 6 ⟨1125, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_103 :
    b6r3a_06a_evBoxOk 6 ⟨1127, 1129, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_104 :
    b6r3a_06a_evBoxOk 6 ⟨1129, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_105 :
    b6r3a_06a_evBoxOk 6 ⟨1131, 1133, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_106 :
    b6r3a_06a_evBoxOk 6 ⟨1133, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_107 :
    b6r3a_06a_evBoxOk 6 ⟨1135, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_108 :
    b6r3a_06a_evBoxOk 6 ⟨1137, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_109 :
    b6r3a_06a_evBoxOk 6 ⟨1139, 1143, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_110 :
    b6r3a_06a_evBoxOk 6 ⟨1143, 1147, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_111 :
    b6r3a_06a_evBoxOk 6 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_112 :
    b6r3a_06a_evBoxOk 6 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_113 :
    b6r3a_06a_evBoxOk 6 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_114 :
    b6r3a_06a_evBoxOk 6 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_115 :
    b6r3a_06a_evBoxOk 6 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_116 :
    b6r3a_06a_evBoxOk 6 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_117 :
    b6r3a_06a_evBoxOk 6 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_118 :
    b6r3a_06a_evBoxOk 6 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_119 :
    b6r3a_06a_evBoxOk 6 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_120 :
    b6r3a_06a_evBoxOk 6 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_121 :
    b6r3a_06a_evBoxOk 6 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_122 :
    b6r3a_06a_evBoxOk 6 ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_123 :
    b6r3a_06a_evBoxOk 6 ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_124 :
    b6r3a_06a_evBoxOk 6 ⟨1199, 1203, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_125 :
    b6r3a_06a_evBoxOk 6 ⟨1203, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_126 :
    b6r3a_06a_evBoxOk 6 ⟨1207, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_127 :
    b6r3a_06a_evBoxOk 6 ⟨1211, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_128 :
    b6r3a_06a_evBoxOk 6 ⟨1215, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_129 :
    b6r3a_06a_evBoxOk 6 ⟨1219, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_130 :
    b6r3a_06a_evBoxOk 6 ⟨1223, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_131 :
    b6r3a_06a_evBoxOk 6 ⟨1227, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_132 :
    b6r3a_06a_evBoxOk 6 ⟨1231, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_133 :
    b6r3a_06a_evBoxOk 6 ⟨1235, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_134 :
    b6r3a_06a_evBoxOk 6 ⟨1239, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_135 :
    b6r3a_06a_evBoxOk 6 ⟨1243, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_136 :
    b6r3a_06a_evBoxOk 6 ⟨1247, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_137 :
    b6r3a_06a_evBoxOk 6 ⟨1251, 1255, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_138 :
    b6r3a_06a_evBoxOk 6 ⟨1255, 1257, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_139 :
    b6r3a_06a_evBoxOk 6 ⟨1257, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_140 :
    b6r3a_06a_evBoxOk 6 ⟨1259, 1261, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_141 :
    b6r3a_06a_evBoxOk 6 ⟨1261, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_142 :
    b6r3a_06a_evBoxOk 6 ⟨1263, 1265, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_143 :
    b6r3a_06a_evBoxOk 6 ⟨1265, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_144 :
    b6r3a_06a_evBoxOk 6 ⟨1267, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_145 :
    b6r3a_06a_evBoxOk 6 ⟨1269, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_146 :
    b6r3a_06a_evBoxOk 6 ⟨1271, 1273, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_147 :
    b6r3a_06a_evBoxOk 6 ⟨1273, 1275, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_148 :
    b6r3a_06a_evBoxOk 6 ⟨1275, 1277, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_149 :
    b6r3a_06a_evBoxOk 6 ⟨1277, 1279, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_150 :
    b6r3a_06a_evBoxOk 6 ⟨1279, 1280, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_151 :
    b6r3a_06a_evBoxOk 6 ⟨1280, 1281, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_152 :
    b6r3a_06a_evBoxOk 6 ⟨1281, 1282, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_153 :
    b6r3a_06a_evBoxOk 6 ⟨1282, 1283, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_154 :
    b6r3a_06a_evBoxOk 6 ⟨1283, 1284, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_155 :
    b6r3a_06a_evBoxOk 6 ⟨1284, 1285, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_156 :
    b6r3a_06a_evBoxOk 6 ⟨1285, 1286, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_157 :
    b6r3a_06a_evBoxOk 6 ⟨1286, 1287, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_158 :
    b6r3a_06a_evBoxOk 6 ⟨1287, 1288, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_159 :
    b6r3a_06a_evBoxOk 6 ⟨1288, 1289, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_160 :
    b6r3a_06a_evBoxOk 6 ⟨1289, 1290, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_161 :
    b6r3a_06a_evBoxOk 6 ⟨1290, 1291, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_162 :
    b6r3a_06a_evBoxOk 6 ⟨1291, 1292, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_163 :
    b6r3a_06a_evBoxOk 6 ⟨1292, 1293, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_164 :
    b6r3a_06a_evBoxOk 6 ⟨1293, 1294, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_165 :
    b6r3a_06a_evBoxOk 6 ⟨1294, 1295, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_166 :
    b6r3a_06a_evBoxOk 6 ⟨1295, 1296, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_167 :
    b6r3a_06a_evBoxOk 6 ⟨1296, 1297, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_168 :
    b6r3a_06a_evBoxOk 6 ⟨1297, 1298, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_169 :
    b6r3a_06a_evBoxOk 6 ⟨1298, 1299, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_170 :
    b6r3a_06a_evBoxOk 6 ⟨1299, 1300, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_171 :
    b6r3a_06a_evBoxOk 6 ⟨1300, 1301, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_172 :
    b6r3a_06a_evBoxOk 6 ⟨1301, 1302, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_173 :
    b6r3a_06a_evBoxOk 6 ⟨1302, 1303, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_174 :
    b6r3a_06a_evBoxOk 6 ⟨1303, 1304, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_175 :
    b6r3a_06a_evBoxOk 6 ⟨652, 653, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_176 :
    b6r3a_06a_evBoxOk 6 ⟨653, 654, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_177 :
    b6r3a_06a_evBoxOk 6 ⟨654, 655, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_178 :
    b6r3a_06a_evBoxOk 6 ⟨655, 656, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_179 :
    b6r3a_06a_evBoxOk 6 ⟨656, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_180 :
    b6r3a_06a_evBoxOk 6 ⟨657, 658, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_181 :
    b6r3a_06a_evBoxOk 6 ⟨658, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_182 :
    b6r3a_06a_evBoxOk 6 ⟨659, 660, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_183 :
    b6r3a_06a_evBoxOk 6 ⟨660, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_184 :
    b6r3a_06a_evBoxOk 6 ⟨661, 662, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_185 :
    b6r3a_06a_evBoxOk 6 ⟨662, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_186 :
    b6r3a_06a_evBoxOk 6 ⟨663, 664, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_187 :
    b6r3a_06a_evBoxOk 6 ⟨664, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_188 :
    b6r3a_06a_evBoxOk 6 ⟨665, 667, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_189 :
    b6r3a_06a_evBoxOk 6 ⟨667, 669, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_190 :
    b6r3a_06a_evBoxOk 6 ⟨669, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_191 :
    b6r3a_06a_evBoxOk 6 ⟨671, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_192 :
    b6r3a_06a_evBoxOk 6 ⟨673, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_193 :
    b6r3a_06a_evBoxOk 6 ⟨675, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_194 :
    b6r3a_06a_evBoxOk 6 ⟨677, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_195 :
    b6r3a_06a_evBoxOk 6 ⟨679, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_196 :
    b6r3a_06a_evBoxOk 6 ⟨681, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_197 :
    b6r3a_06a_evBoxOk 6 ⟨683, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_198 :
    b6r3a_06a_evBoxOk 6 ⟨685, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_199 :
    b6r3a_06a_evBoxOk 6 ⟨687, 689, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_200 :
    b6r3a_06a_evBoxOk 6 ⟨689, 691, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_201 :
    b6r3a_06a_evBoxOk 6 ⟨691, 693, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_202 :
    b6r3a_06a_evBoxOk 6 ⟨693, 695, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_203 :
    b6r3a_06a_evBoxOk 6 ⟨695, 697, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_204 :
    b6r3a_06a_evBoxOk 6 ⟨697, 699, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_205 :
    b6r3a_06a_evBoxOk 6 ⟨699, 701, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_206 :
    b6r3a_06a_evBoxOk 6 ⟨701, 705, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_207 :
    b6r3a_06a_evBoxOk 6 ⟨705, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_208 :
    b6r3a_06a_evBoxOk 6 ⟨709, 713, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_209 :
    b6r3a_06a_evBoxOk 6 ⟨713, 717, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_210 :
    b6r3a_06a_evBoxOk 6 ⟨717, 721, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_211 :
    b6r3a_06a_evBoxOk 6 ⟨721, 725, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_212 :
    b6r3a_06a_evBoxOk 6 ⟨725, 729, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_213 :
    b6r3a_06a_evBoxOk 6 ⟨729, 733, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_214 :
    b6r3a_06a_evBoxOk 6 ⟨733, 737, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_215 :
    b6r3a_06a_evBoxOk 6 ⟨737, 741, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_216 :
    b6r3a_06a_evBoxOk 6 ⟨741, 745, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_217 :
    b6r3a_06a_evBoxOk 6 ⟨745, 749, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_218 :
    b6r3a_06a_evBoxOk 6 ⟨749, 753, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_219 :
    b6r3a_06a_evBoxOk 6 ⟨753, 757, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_220 :
    b6r3a_06a_evBoxOk 6 ⟨757, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_221 :
    b6r3a_06a_evBoxOk 6 ⟨761, 765, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_222 :
    b6r3a_06a_evBoxOk 6 ⟨765, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_223 :
    b6r3a_06a_evBoxOk 6 ⟨769, 773, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_224 :
    b6r3a_06a_evBoxOk 6 ⟨773, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_225 :
    b6r3a_06a_evBoxOk 6 ⟨777, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_226 :
    b6r3a_06a_evBoxOk 6 ⟨781, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_227 :
    b6r3a_06a_evBoxOk 6 ⟨785, 789, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_228 :
    b6r3a_06a_evBoxOk 6 ⟨789, 793, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_229 :
    b6r3a_06a_evBoxOk 6 ⟨793, 797, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_230 :
    b6r3a_06a_evBoxOk 6 ⟨797, 801, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_231 :
    b6r3a_06a_evBoxOk 6 ⟨801, 805, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_232 :
    b6r3a_06a_evBoxOk 6 ⟨805, 809, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_233 :
    b6r3a_06a_evBoxOk 6 ⟨809, 813, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_234 :
    b6r3a_06a_evBoxOk 6 ⟨813, 817, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_235 :
    b6r3a_06a_evBoxOk 6 ⟨817, 821, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_236 :
    b6r3a_06a_evBoxOk 6 ⟨821, 825, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_237 :
    b6r3a_06a_evBoxOk 6 ⟨825, 829, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_238 :
    b6r3a_06a_evBoxOk 6 ⟨829, 833, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_239 :
    b6r3a_06a_evBoxOk 6 ⟨833, 841, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_240 :
    b6r3a_06a_evBoxOk 6 ⟨841, 849, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_241 :
    b6r3a_06a_evBoxOk 6 ⟨849, 857, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_242 :
    b6r3a_06a_evBoxOk 6 ⟨857, 865, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_243 :
    b6r3a_06a_evBoxOk 6 ⟨865, 873, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_244 :
    b6r3a_06a_evBoxOk 6 ⟨873, 881, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_245 :
    b6r3a_06a_evBoxOk 6 ⟨881, 889, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_246 :
    b6r3a_06a_evBoxOk 6 ⟨889, 897, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_247 :
    b6r3a_06a_evBoxOk 6 ⟨897, 905, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_248 :
    b6r3a_06a_evBoxOk 6 ⟨905, 913, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_249 :
    b6r3a_06a_evBoxOk 6 ⟨913, 921, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_250 :
    b6r3a_06a_evBoxOk 6 ⟨921, 929, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_251 :
    b6r3a_06a_evBoxOk 6 ⟨929, 937, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_252 :
    b6r3a_06a_evBoxOk 6 ⟨937, 945, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_253 :
    b6r3a_06a_evBoxOk 6 ⟨945, 953, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_254 :
    b6r3a_06a_evBoxOk 6 ⟨953, 961, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_255 :
    b6r3a_06a_evBoxOk 6 ⟨961, 969, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_256 :
    b6r3a_06a_evBoxOk 6 ⟨969, 977, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_257 :
    b6r3a_06a_evBoxOk 6 ⟨977, 985, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_258 :
    b6r3a_06a_evBoxOk 6 ⟨985, 993, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_259 :
    b6r3a_06a_evBoxOk 6 ⟨993, 1001, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_260 :
    b6r3a_06a_evBoxOk 6 ⟨1001, 1009, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_261 :
    b6r3a_06a_evBoxOk 6 ⟨1009, 1017, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_262 :
    b6r3a_06a_evBoxOk 6 ⟨1017, 1025, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_263 :
    b6r3a_06a_evBoxOk 6 ⟨1025, 1033, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_264 :
    b6r3a_06a_evBoxOk 6 ⟨1033, 1049, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_265 :
    b6r3a_06a_evBoxOk 6 ⟨1049, 1065, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_266 :
    b6r3a_06a_evBoxOk 6 ⟨1065, 1081, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_267 :
    b6r3a_06a_evBoxOk 6 ⟨1081, 1097, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_268 :
    b6r3a_06a_evBoxOk 6 ⟨1097, 1113, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_269 :
    b6r3a_06a_evBoxOk 6 ⟨1113, 1129, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_270 :
    b6r3a_06a_evBoxOk 6 ⟨1129, 1145, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_271 :
    b6r3a_06a_evBoxOk 6 ⟨1145, 1161, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_272 :
    b6r3a_06a_evBoxOk 6 ⟨1161, 1177, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_273 :
    b6r3a_06a_evBoxOk 6 ⟨1177, 1193, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_274 :
    b6r3a_06a_evBoxOk 6 ⟨1193, 1209, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_275 :
    b6r3a_06a_evBoxOk 6 ⟨1209, 1225, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_276 :
    b6r3a_06a_evBoxOk 6 ⟨1225, 1241, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_277 :
    b6r3a_06a_evBoxOk 6 ⟨1241, 1257, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_278 :
    b6r3a_06a_evBoxOk 6 ⟨1257, 1273, 64, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_279 :
    b6r3a_06a_evBoxOk 6 ⟨1273, 1289, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_280 :
    b6r3a_06a_evBoxOk 6 ⟨1289, 1305, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_281 :
    b6r3a_06a_evBoxOk 6 ⟨1305, 1321, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_282 :
    b6r3a_06a_evBoxOk 6 ⟨1321, 1337, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_283 :
    b6r3a_06a_evBoxOk 6 ⟨1337, 1369, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_284 :
    b6r3a_06a_evBoxOk 6 ⟨1369, 1401, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_285 :
    b6r3a_06a_evBoxOk 6 ⟨1401, 1433, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_286 :
    b6r3a_06a_evBoxOk 6 ⟨1433, 1465, 64, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_287 :
    b6r3a_06a_evBoxOk 6 ⟨1465, 1497, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_288 :
    b6r3a_06a_evBoxOk 6 ⟨1497, 1529, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_289 :
    b6r3a_06a_evBoxOk 6 ⟨1529, 1561, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_290 :
    b6r3a_06a_evBoxOk 6 ⟨1561, 1593, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_291 :
    b6r3a_06a_evBoxOk 6 ⟨1593, 1625, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_292 :
    b6r3a_06a_evBoxOk 6 ⟨1625, 1657, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_293 :
    b6r3a_06a_evBoxOk 6 ⟨1657, 1689, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_294 :
    b6r3a_06a_evBoxOk 6 ⟨1689, 1721, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_295 :
    b6r3a_06a_evBoxOk 6 ⟨1721, 1753, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_296 :
    b6r3a_06a_evBoxOk 6 ⟨1753, 1785, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_297 :
    b6r3a_06a_evBoxOk 6 ⟨1785, 1817, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_298 :
    b6r3a_06a_evBoxOk 6 ⟨1817, 1849, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_299 :
    b6r3a_06a_evBoxOk 6 ⟨1849, 1881, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_300 :
    b6r3a_06a_evBoxOk 6 ⟨1881, 1913, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_301 :
    b6r3a_06a_evBoxOk 6 ⟨1913, 1977, 64, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_302 :
    b6r3a_06a_evBoxOk 6 ⟨1977, 2041, 64, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_303 :
    b6r3a_06a_evBoxOk 6 ⟨2041, 2105, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_304 :
    b6r3a_06a_evBoxOk 6 ⟨2105, 2169, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_305 :
    b6r3a_06a_evBoxOk 6 ⟨2169, 2233, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_306 :
    b6r3a_06a_evBoxOk 6 ⟨2233, 2297, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_307 :
    b6r3a_06a_evBoxOk 6 ⟨2297, 2361, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_308 :
    b6r3a_06a_evBoxOk 6 ⟨2361, 2425, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_309 :
    b6r3a_06a_evBoxOk 6 ⟨2425, 2489, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_310 :
    b6r3a_06a_evBoxOk 6 ⟨2489, 2553, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_311 :
    b6r3a_06a_evBoxOk 6 ⟨2553, 2617, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_312 :
    b6r3a_06a_evBoxOk 6 ⟨2617, 2681, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_313 :
    b6r3a_06a_evBoxOk 6 ⟨2681, 2745, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_314 :
    b6r3a_06a_evBoxOk 6 ⟨2745, 2809, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_315 :
    b6r3a_06a_evBoxOk 6 ⟨2809, 2873, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_316 :
    b6r3a_06a_evBoxOk 6 ⟨2873, 2937, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_317 :
    b6r3a_06a_evBoxOk 6 ⟨2937, 3001, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_318 :
    b6r3a_06a_evBoxOk 6 ⟨3001, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r3a_06a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06a_m11 b6r3a_06a_m12 b6r3a_06a_m22
      b6r3a_06a_m11Col b6r3a_06a_m12Col b6r3a_06a_m22Col
      b6r3a_06a_hsI b6r3a_06a_hσI b6r3a_06a_heI
      6 48 1
      532 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06a_m11 b6r3a_06a_m12 b6r3a_06a_m22
      b6r3a_06a_m11Col b6r3a_06a_m12Col b6r3a_06a_m22Col
      b6r3a_06a_hsI b6r3a_06a_hσI b6r3a_06a_heI
      6 48 1
      7 1 (b6r3a_06a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_59 <|
  hr
private theorem b6r3a_06a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06a_m11 b6r3a_06a_m12 b6r3a_06a_m22
      b6r3a_06a_m11Col b6r3a_06a_m12Col b6r3a_06a_m22Col
      b6r3a_06a_hsI b6r3a_06a_hσI b6r3a_06a_heI
      6 48 1
      1183 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06a_m11 b6r3a_06a_m12 b6r3a_06a_m22
      b6r3a_06a_m11Col b6r3a_06a_m12Col b6r3a_06a_m22Col
      b6r3a_06a_hsI b6r3a_06a_hσI b6r3a_06a_heI
      6 48 1
      532 64 (b6r3a_06a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_119 <|
  hr
private theorem b6r3a_06a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06a_m11 b6r3a_06a_m12 b6r3a_06a_m22
      b6r3a_06a_m11Col b6r3a_06a_m12Col b6r3a_06a_m22Col
      b6r3a_06a_hsI b6r3a_06a_hσI b6r3a_06a_heI
      6 48 1
      657 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06a_m11 b6r3a_06a_m12 b6r3a_06a_m22
      b6r3a_06a_m11Col b6r3a_06a_m12Col b6r3a_06a_m22Col
      b6r3a_06a_hsI b6r3a_06a_hσI b6r3a_06a_heI
      6 48 1
      1183 128 (b6r3a_06a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_179 <|
  hr
private theorem b6r3a_06a_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06a_m11 b6r3a_06a_m12 b6r3a_06a_m22
      b6r3a_06a_m11Col b6r3a_06a_m12Col b6r3a_06a_m22Col
      b6r3a_06a_hsI b6r3a_06a_hσI b6r3a_06a_heI
      6 48 1
      841 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06a_m11 b6r3a_06a_m12 b6r3a_06a_m22
      b6r3a_06a_m11Col b6r3a_06a_m12Col b6r3a_06a_m22Col
      b6r3a_06a_hsI b6r3a_06a_hσI b6r3a_06a_heI
      6 48 1
      657 64 (b6r3a_06a_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_239 <|
  hr
private theorem b6r3a_06a_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06a_m11 b6r3a_06a_m12 b6r3a_06a_m22
      b6r3a_06a_m11Col b6r3a_06a_m12Col b6r3a_06a_m22Col
      b6r3a_06a_hsI b6r3a_06a_hσI b6r3a_06a_heI
      6 48 1
      1881 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06a_m11 b6r3a_06a_m12 b6r3a_06a_m22
      b6r3a_06a_m11Col b6r3a_06a_m12Col b6r3a_06a_m22Col
      b6r3a_06a_hsI b6r3a_06a_hσI b6r3a_06a_heI
      6 48 1
      841 64 (b6r3a_06a_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_299 <|
  hr
private theorem b6r3a_06a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06a_m11 b6r3a_06a_m12 b6r3a_06a_m22
      b6r3a_06a_m11Col b6r3a_06a_m12Col b6r3a_06a_m22Col
      b6r3a_06a_hsI b6r3a_06a_hσI b6r3a_06a_heI
      6 48 1
      1881 64 b6r3a_06a_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r3a_06a_ev6_318 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r3a_06a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06a_m11 b6r3a_06a_m12 b6r3a_06a_m22
      b6r3a_06a_m11Col b6r3a_06a_m12Col b6r3a_06a_m22Col
      b6r3a_06a_hsI b6r3a_06a_hσI b6r3a_06a_heI
      6 48 1
      7 1 b6r3a_06a_ev6_boxes = true :=
  b6r3a_06a_ev6_ok_s0 <|
  b6r3a_06a_ev6_ok_s1 <|
  b6r3a_06a_ev6_ok_s2 <|
  b6r3a_06a_ev6_ok_s3 <|
  b6r3a_06a_ev6_ok_s4 <|
  b6r3a_06a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
