/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH00Core

/-!
# Mixed Even Chunk 3 for `[0.517,0.51735]x[1.397,1.39725]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6sh_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_00_ev6_0 :
    b6sh_00_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_1 :
    b6sh_00_evBoxOk 6 ⟨1793, 1794, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_2 :
    b6sh_00_evBoxOk 6 ⟨1794, 1795, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_3 :
    b6sh_00_evBoxOk 6 ⟨1795, 1796, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_4 :
    b6sh_00_evBoxOk 6 ⟨1796, 1797, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_5 :
    b6sh_00_evBoxOk 6 ⟨1797, 1798, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_6 :
    b6sh_00_evBoxOk 6 ⟨1798, 1799, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_7 :
    b6sh_00_evBoxOk 6 ⟨1799, 1800, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_8 :
    b6sh_00_evBoxOk 6 ⟨1800, 1801, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_9 :
    b6sh_00_evBoxOk 6 ⟨1801, 1802, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_10 :
    b6sh_00_evBoxOk 6 ⟨901, 902, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_11 :
    b6sh_00_evBoxOk 6 ⟨902, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_12 :
    b6sh_00_evBoxOk 6 ⟨903, 904, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_13 :
    b6sh_00_evBoxOk 6 ⟨904, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_14 :
    b6sh_00_evBoxOk 6 ⟨905, 906, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_15 :
    b6sh_00_evBoxOk 6 ⟨453, 454, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_16 :
    b6sh_00_evBoxOk 6 ⟨454, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_17 :
    b6sh_00_evBoxOk 6 ⟨455, 456, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_18 :
    b6sh_00_evBoxOk 6 ⟨456, 457, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_19 :
    b6sh_00_evBoxOk 6 ⟨457, 458, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_20 :
    b6sh_00_evBoxOk 6 ⟨458, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_21 :
    b6sh_00_evBoxOk 6 ⟨459, 460, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_22 :
    b6sh_00_evBoxOk 6 ⟨460, 461, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_23 :
    b6sh_00_evBoxOk 6 ⟨461, 462, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_24 :
    b6sh_00_evBoxOk 6 ⟨231, 232, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_25 :
    b6sh_00_evBoxOk 6 ⟨232, 233, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_26 :
    b6sh_00_evBoxOk 6 ⟨233, 234, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_27 :
    b6sh_00_evBoxOk 6 ⟨234, 235, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_28 :
    b6sh_00_evBoxOk 6 ⟨235, 236, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_29 :
    b6sh_00_evBoxOk 6 ⟨236, 237, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_30 :
    b6sh_00_evBoxOk 6 ⟨237, 238, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_31 :
    b6sh_00_evBoxOk 6 ⟨238, 239, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_32 :
    b6sh_00_evBoxOk 6 ⟨239, 240, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_33 :
    b6sh_00_evBoxOk 6 ⟨240, 241, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_34 :
    b6sh_00_evBoxOk 6 ⟨241, 242, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_35 :
    b6sh_00_evBoxOk 6 ⟨242, 243, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_36 :
    b6sh_00_evBoxOk 6 ⟨243, 244, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_37 :
    b6sh_00_evBoxOk 6 ⟨244, 245, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_38 :
    b6sh_00_evBoxOk 6 ⟨245, 246, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_39 :
    b6sh_00_evBoxOk 6 ⟨246, 247, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_40 :
    b6sh_00_evBoxOk 6 ⟨247, 248, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_41 :
    b6sh_00_evBoxOk 6 ⟨248, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_42 :
    b6sh_00_evBoxOk 6 ⟨249, 250, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_43 :
    b6sh_00_evBoxOk 6 ⟨250, 251, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_44 :
    b6sh_00_evBoxOk 6 ⟨251, 252, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_45 :
    b6sh_00_evBoxOk 6 ⟨252, 253, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_46 :
    b6sh_00_evBoxOk 6 ⟨253, 254, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_47 :
    b6sh_00_evBoxOk 6 ⟨254, 255, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_48 :
    b6sh_00_evBoxOk 6 ⟨510, 511, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_49 :
    b6sh_00_evBoxOk 6 ⟨511, 512, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_50 :
    b6sh_00_evBoxOk 6 ⟨512, 513, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_51 :
    b6sh_00_evBoxOk 6 ⟨513, 514, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_52 :
    b6sh_00_evBoxOk 6 ⟨514, 515, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_53 :
    b6sh_00_evBoxOk 6 ⟨515, 516, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_54 :
    b6sh_00_evBoxOk 6 ⟨516, 517, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_55 :
    b6sh_00_evBoxOk 6 ⟨517, 518, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_56 :
    b6sh_00_evBoxOk 6 ⟨518, 519, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_57 :
    b6sh_00_evBoxOk 6 ⟨519, 520, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_58 :
    b6sh_00_evBoxOk 6 ⟨520, 521, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_59 :
    b6sh_00_evBoxOk 6 ⟨521, 522, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_60 :
    b6sh_00_evBoxOk 6 ⟨522, 523, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_61 :
    b6sh_00_evBoxOk 6 ⟨523, 524, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_62 :
    b6sh_00_evBoxOk 6 ⟨524, 525, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_63 :
    b6sh_00_evBoxOk 6 ⟨525, 526, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_64 :
    b6sh_00_evBoxOk 6 ⟨526, 527, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_65 :
    b6sh_00_evBoxOk 6 ⟨527, 528, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_66 :
    b6sh_00_evBoxOk 6 ⟨528, 529, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_67 :
    b6sh_00_evBoxOk 6 ⟨529, 530, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_68 :
    b6sh_00_evBoxOk 6 ⟨530, 531, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_69 :
    b6sh_00_evBoxOk 6 ⟨531, 532, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_70 :
    b6sh_00_evBoxOk 6 ⟨1064, 1065, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_71 :
    b6sh_00_evBoxOk 6 ⟨1065, 1066, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_72 :
    b6sh_00_evBoxOk 6 ⟨1066, 1067, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_73 :
    b6sh_00_evBoxOk 6 ⟨1067, 1068, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_74 :
    b6sh_00_evBoxOk 6 ⟨1068, 1069, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_75 :
    b6sh_00_evBoxOk 6 ⟨1069, 1070, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_76 :
    b6sh_00_evBoxOk 6 ⟨1070, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_77 :
    b6sh_00_evBoxOk 6 ⟨1071, 1072, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_78 :
    b6sh_00_evBoxOk 6 ⟨1072, 1073, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_79 :
    b6sh_00_evBoxOk 6 ⟨1073, 1074, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_80 :
    b6sh_00_evBoxOk 6 ⟨1074, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_81 :
    b6sh_00_evBoxOk 6 ⟨1075, 1077, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_82 :
    b6sh_00_evBoxOk 6 ⟨1077, 1079, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_83 :
    b6sh_00_evBoxOk 6 ⟨1079, 1081, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_84 :
    b6sh_00_evBoxOk 6 ⟨1081, 1083, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_85 :
    b6sh_00_evBoxOk 6 ⟨1083, 1085, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_86 :
    b6sh_00_evBoxOk 6 ⟨1085, 1087, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_87 :
    b6sh_00_evBoxOk 6 ⟨1087, 1089, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_88 :
    b6sh_00_evBoxOk 6 ⟨1089, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_89 :
    b6sh_00_evBoxOk 6 ⟨1091, 1093, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_90 :
    b6sh_00_evBoxOk 6 ⟨1093, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_91 :
    b6sh_00_evBoxOk 6 ⟨1095, 1097, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_92 :
    b6sh_00_evBoxOk 6 ⟨1097, 1099, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_93 :
    b6sh_00_evBoxOk 6 ⟨1099, 1101, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_94 :
    b6sh_00_evBoxOk 6 ⟨1101, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_95 :
    b6sh_00_evBoxOk 6 ⟨1103, 1105, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_96 :
    b6sh_00_evBoxOk 6 ⟨1105, 1107, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_97 :
    b6sh_00_evBoxOk 6 ⟨1107, 1109, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_98 :
    b6sh_00_evBoxOk 6 ⟨1109, 1111, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_99 :
    b6sh_00_evBoxOk 6 ⟨1111, 1115, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_100 :
    b6sh_00_evBoxOk 6 ⟨1115, 1119, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_101 :
    b6sh_00_evBoxOk 6 ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_102 :
    b6sh_00_evBoxOk 6 ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_103 :
    b6sh_00_evBoxOk 6 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_104 :
    b6sh_00_evBoxOk 6 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_105 :
    b6sh_00_evBoxOk 6 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_106 :
    b6sh_00_evBoxOk 6 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_107 :
    b6sh_00_evBoxOk 6 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_108 :
    b6sh_00_evBoxOk 6 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_109 :
    b6sh_00_evBoxOk 6 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_110 :
    b6sh_00_evBoxOk 6 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_111 :
    b6sh_00_evBoxOk 6 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_112 :
    b6sh_00_evBoxOk 6 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_113 :
    b6sh_00_evBoxOk 6 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_114 :
    b6sh_00_evBoxOk 6 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_115 :
    b6sh_00_evBoxOk 6 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_116 :
    b6sh_00_evBoxOk 6 ⟨1179, 1183, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_117 :
    b6sh_00_evBoxOk 6 ⟨1183, 1187, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_118 :
    b6sh_00_evBoxOk 6 ⟨1187, 1191, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_119 :
    b6sh_00_evBoxOk 6 ⟨1191, 1195, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_120 :
    b6sh_00_evBoxOk 6 ⟨1195, 1199, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_121 :
    b6sh_00_evBoxOk 6 ⟨1199, 1203, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_122 :
    b6sh_00_evBoxOk 6 ⟨1203, 1207, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_123 :
    b6sh_00_evBoxOk 6 ⟨1207, 1211, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_124 :
    b6sh_00_evBoxOk 6 ⟨1211, 1215, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_125 :
    b6sh_00_evBoxOk 6 ⟨1215, 1219, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_126 :
    b6sh_00_evBoxOk 6 ⟨1219, 1223, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_127 :
    b6sh_00_evBoxOk 6 ⟨1223, 1227, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_128 :
    b6sh_00_evBoxOk 6 ⟨1227, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_129 :
    b6sh_00_evBoxOk 6 ⟨1231, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_130 :
    b6sh_00_evBoxOk 6 ⟨1235, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_131 :
    b6sh_00_evBoxOk 6 ⟨1239, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_132 :
    b6sh_00_evBoxOk 6 ⟨1243, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_133 :
    b6sh_00_evBoxOk 6 ⟨1247, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_134 :
    b6sh_00_evBoxOk 6 ⟨1251, 1255, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_135 :
    b6sh_00_evBoxOk 6 ⟨1255, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_136 :
    b6sh_00_evBoxOk 6 ⟨1259, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_137 :
    b6sh_00_evBoxOk 6 ⟨1263, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_138 :
    b6sh_00_evBoxOk 6 ⟨1267, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_139 :
    b6sh_00_evBoxOk 6 ⟨1271, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_140 :
    b6sh_00_evBoxOk 6 ⟨1275, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_141 :
    b6sh_00_evBoxOk 6 ⟨1279, 1283, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_142 :
    b6sh_00_evBoxOk 6 ⟨1283, 1287, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_143 :
    b6sh_00_evBoxOk 6 ⟨1287, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_144 :
    b6sh_00_evBoxOk 6 ⟨1289, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_145 :
    b6sh_00_evBoxOk 6 ⟨1291, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_146 :
    b6sh_00_evBoxOk 6 ⟨1293, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_147 :
    b6sh_00_evBoxOk 6 ⟨1295, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_148 :
    b6sh_00_evBoxOk 6 ⟨1297, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_149 :
    b6sh_00_evBoxOk 6 ⟨1299, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_150 :
    b6sh_00_evBoxOk 6 ⟨1301, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_151 :
    b6sh_00_evBoxOk 6 ⟨1303, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_152 :
    b6sh_00_evBoxOk 6 ⟨1305, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_153 :
    b6sh_00_evBoxOk 6 ⟨1307, 1309, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_154 :
    b6sh_00_evBoxOk 6 ⟨1309, 1311, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_155 :
    b6sh_00_evBoxOk 6 ⟨1311, 1313, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_156 :
    b6sh_00_evBoxOk 6 ⟨1313, 1315, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_157 :
    b6sh_00_evBoxOk 6 ⟨1315, 1317, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_158 :
    b6sh_00_evBoxOk 6 ⟨1317, 1319, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_159 :
    b6sh_00_evBoxOk 6 ⟨1319, 1320, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_160 :
    b6sh_00_evBoxOk 6 ⟨1320, 1321, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_161 :
    b6sh_00_evBoxOk 6 ⟨1321, 1322, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_162 :
    b6sh_00_evBoxOk 6 ⟨1322, 1323, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_163 :
    b6sh_00_evBoxOk 6 ⟨1323, 1324, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_164 :
    b6sh_00_evBoxOk 6 ⟨1324, 1325, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_165 :
    b6sh_00_evBoxOk 6 ⟨1325, 1326, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_166 :
    b6sh_00_evBoxOk 6 ⟨1326, 1327, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_167 :
    b6sh_00_evBoxOk 6 ⟨1327, 1328, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_168 :
    b6sh_00_evBoxOk 6 ⟨1328, 1329, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_169 :
    b6sh_00_evBoxOk 6 ⟨1329, 1330, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_170 :
    b6sh_00_evBoxOk 6 ⟨1330, 1331, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_171 :
    b6sh_00_evBoxOk 6 ⟨1331, 1332, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_172 :
    b6sh_00_evBoxOk 6 ⟨1332, 1333, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_173 :
    b6sh_00_evBoxOk 6 ⟨1333, 1334, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_174 :
    b6sh_00_evBoxOk 6 ⟨1334, 1335, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_175 :
    b6sh_00_evBoxOk 6 ⟨1335, 1336, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_176 :
    b6sh_00_evBoxOk 6 ⟨1336, 1337, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_177 :
    b6sh_00_evBoxOk 6 ⟨1337, 1338, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_178 :
    b6sh_00_evBoxOk 6 ⟨1338, 1339, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_179 :
    b6sh_00_evBoxOk 6 ⟨1339, 1340, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_180 :
    b6sh_00_evBoxOk 6 ⟨1340, 1341, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_181 :
    b6sh_00_evBoxOk 6 ⟨1341, 1342, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_182 :
    b6sh_00_evBoxOk 6 ⟨1342, 1343, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_183 :
    b6sh_00_evBoxOk 6 ⟨1343, 1345, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_184 :
    b6sh_00_evBoxOk 6 ⟨1345, 1347, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_185 :
    b6sh_00_evBoxOk 6 ⟨1347, 1349, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_186 :
    b6sh_00_evBoxOk 6 ⟨1349, 1351, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_187 :
    b6sh_00_evBoxOk 6 ⟨1351, 1353, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_188 :
    b6sh_00_evBoxOk 6 ⟨1353, 1355, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_189 :
    b6sh_00_evBoxOk 6 ⟨1355, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_190 :
    b6sh_00_evBoxOk 6 ⟨1357, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_191 :
    b6sh_00_evBoxOk 6 ⟨1359, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_192 :
    b6sh_00_evBoxOk 6 ⟨1361, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_193 :
    b6sh_00_evBoxOk 6 ⟨1363, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_194 :
    b6sh_00_evBoxOk 6 ⟨1365, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_195 :
    b6sh_00_evBoxOk 6 ⟨1367, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_196 :
    b6sh_00_evBoxOk 6 ⟨1369, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_197 :
    b6sh_00_evBoxOk 6 ⟨1371, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_198 :
    b6sh_00_evBoxOk 6 ⟨1373, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_199 :
    b6sh_00_evBoxOk 6 ⟨1375, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_200 :
    b6sh_00_evBoxOk 6 ⟨1377, 1381, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_201 :
    b6sh_00_evBoxOk 6 ⟨1381, 1385, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_202 :
    b6sh_00_evBoxOk 6 ⟨1385, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_203 :
    b6sh_00_evBoxOk 6 ⟨1389, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_204 :
    b6sh_00_evBoxOk 6 ⟨1393, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_205 :
    b6sh_00_evBoxOk 6 ⟨1397, 1401, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_206 :
    b6sh_00_evBoxOk 6 ⟨1401, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_207 :
    b6sh_00_evBoxOk 6 ⟨1405, 1409, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_208 :
    b6sh_00_evBoxOk 6 ⟨1409, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_209 :
    b6sh_00_evBoxOk 6 ⟨1413, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_210 :
    b6sh_00_evBoxOk 6 ⟨1417, 1421, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_211 :
    b6sh_00_evBoxOk 6 ⟨1421, 1425, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_212 :
    b6sh_00_evBoxOk 6 ⟨1425, 1429, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_213 :
    b6sh_00_evBoxOk 6 ⟨1429, 1433, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_214 :
    b6sh_00_evBoxOk 6 ⟨1433, 1437, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_215 :
    b6sh_00_evBoxOk 6 ⟨1437, 1441, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_216 :
    b6sh_00_evBoxOk 6 ⟨1441, 1445, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_217 :
    b6sh_00_evBoxOk 6 ⟨1445, 1449, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_218 :
    b6sh_00_evBoxOk 6 ⟨1449, 1453, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_219 :
    b6sh_00_evBoxOk 6 ⟨1453, 1457, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_220 :
    b6sh_00_evBoxOk 6 ⟨1457, 1461, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_221 :
    b6sh_00_evBoxOk 6 ⟨1461, 1465, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_222 :
    b6sh_00_evBoxOk 6 ⟨1465, 1473, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_223 :
    b6sh_00_evBoxOk 6 ⟨1473, 1481, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_224 :
    b6sh_00_evBoxOk 6 ⟨1481, 1489, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_225 :
    b6sh_00_evBoxOk 6 ⟨1489, 1497, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_226 :
    b6sh_00_evBoxOk 6 ⟨1497, 1505, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_227 :
    b6sh_00_evBoxOk 6 ⟨1505, 1513, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_228 :
    b6sh_00_evBoxOk 6 ⟨1513, 1521, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_229 :
    b6sh_00_evBoxOk 6 ⟨1521, 1529, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_230 :
    b6sh_00_evBoxOk 6 ⟨1529, 1537, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_231 :
    b6sh_00_evBoxOk 6 ⟨1537, 1545, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_232 :
    b6sh_00_evBoxOk 6 ⟨1545, 1553, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_233 :
    b6sh_00_evBoxOk 6 ⟨1553, 1561, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_234 :
    b6sh_00_evBoxOk 6 ⟨1561, 1569, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_235 :
    b6sh_00_evBoxOk 6 ⟨1569, 1577, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_236 :
    b6sh_00_evBoxOk 6 ⟨1577, 1585, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_237 :
    b6sh_00_evBoxOk 6 ⟨1585, 1593, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_238 :
    b6sh_00_evBoxOk 6 ⟨1593, 1601, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_239 :
    b6sh_00_evBoxOk 6 ⟨1601, 1609, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_240 :
    b6sh_00_evBoxOk 6 ⟨1609, 1617, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_241 :
    b6sh_00_evBoxOk 6 ⟨1617, 1625, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_242 :
    b6sh_00_evBoxOk 6 ⟨1625, 1633, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_243 :
    b6sh_00_evBoxOk 6 ⟨1633, 1641, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_244 :
    b6sh_00_evBoxOk 6 ⟨1641, 1649, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_245 :
    b6sh_00_evBoxOk 6 ⟨1649, 1657, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_246 :
    b6sh_00_evBoxOk 6 ⟨1657, 1665, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_247 :
    b6sh_00_evBoxOk 6 ⟨1665, 1681, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_248 :
    b6sh_00_evBoxOk 6 ⟨1681, 1697, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_249 :
    b6sh_00_evBoxOk 6 ⟨1697, 1713, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_250 :
    b6sh_00_evBoxOk 6 ⟨1713, 1729, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_251 :
    b6sh_00_evBoxOk 6 ⟨1729, 1745, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_252 :
    b6sh_00_evBoxOk 6 ⟨1745, 1761, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_253 :
    b6sh_00_evBoxOk 6 ⟨1761, 1777, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_254 :
    b6sh_00_evBoxOk 6 ⟨1777, 1793, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_255 :
    b6sh_00_evBoxOk 6 ⟨1793, 1809, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_256 :
    b6sh_00_evBoxOk 6 ⟨1809, 1825, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_257 :
    b6sh_00_evBoxOk 6 ⟨1825, 1841, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_258 :
    b6sh_00_evBoxOk 6 ⟨1841, 1857, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_259 :
    b6sh_00_evBoxOk 6 ⟨1857, 1873, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_260 :
    b6sh_00_evBoxOk 6 ⟨1873, 1889, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_261 :
    b6sh_00_evBoxOk 6 ⟨1889, 1905, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_262 :
    b6sh_00_evBoxOk 6 ⟨1905, 1921, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_263 :
    b6sh_00_evBoxOk 6 ⟨1921, 1937, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_264 :
    b6sh_00_evBoxOk 6 ⟨1937, 1953, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_265 :
    b6sh_00_evBoxOk 6 ⟨1953, 1985, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_266 :
    b6sh_00_evBoxOk 6 ⟨1985, 2017, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_267 :
    b6sh_00_evBoxOk 6 ⟨2017, 2049, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_268 :
    b6sh_00_evBoxOk 6 ⟨2049, 2081, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_269 :
    b6sh_00_evBoxOk 6 ⟨2081, 2113, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_270 :
    b6sh_00_evBoxOk 6 ⟨2113, 2145, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_271 :
    b6sh_00_evBoxOk 6 ⟨2145, 2177, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_272 :
    b6sh_00_evBoxOk 6 ⟨2177, 2209, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_273 :
    b6sh_00_evBoxOk 6 ⟨2209, 2241, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_274 :
    b6sh_00_evBoxOk 6 ⟨2241, 2273, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_275 :
    b6sh_00_evBoxOk 6 ⟨2273, 2305, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_276 :
    b6sh_00_evBoxOk 6 ⟨2305, 2337, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_277 :
    b6sh_00_evBoxOk 6 ⟨2337, 2369, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_278 :
    b6sh_00_evBoxOk 6 ⟨2369, 2401, 128, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_279 :
    b6sh_00_evBoxOk 6 ⟨2401, 2433, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_280 :
    b6sh_00_evBoxOk 6 ⟨2433, 2465, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_281 :
    b6sh_00_evBoxOk 6 ⟨2465, 2529, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_282 :
    b6sh_00_evBoxOk 6 ⟨2529, 2593, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_283 :
    b6sh_00_evBoxOk 6 ⟨2593, 2657, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_284 :
    b6sh_00_evBoxOk 6 ⟨2657, 2721, 128, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_285 :
    b6sh_00_evBoxOk 6 ⟨2721, 2785, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_286 :
    b6sh_00_evBoxOk 6 ⟨2785, 2849, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_287 :
    b6sh_00_evBoxOk 6 ⟨2849, 2913, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_288 :
    b6sh_00_evBoxOk 6 ⟨2913, 2977, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_289 :
    b6sh_00_evBoxOk 6 ⟨2977, 3041, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_290 :
    b6sh_00_evBoxOk 6 ⟨3041, 3105, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_291 :
    b6sh_00_evBoxOk 6 ⟨3105, 3169, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_292 :
    b6sh_00_evBoxOk 6 ⟨3169, 3233, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_293 :
    b6sh_00_evBoxOk 6 ⟨3233, 3297, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_294 :
    b6sh_00_evBoxOk 6 ⟨3297, 3361, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_295 :
    b6sh_00_evBoxOk 6 ⟨3361, 3425, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_296 :
    b6sh_00_evBoxOk 6 ⟨3425, 3489, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_297 :
    b6sh_00_evBoxOk 6 ⟨3489, 3617, 128, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_298 :
    b6sh_00_evBoxOk 6 ⟨3617, 3745, 128, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_299 :
    b6sh_00_evBoxOk 6 ⟨3745, 3873, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_300 :
    b6sh_00_evBoxOk 6 ⟨3873, 4001, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_301 :
    b6sh_00_evBoxOk 6 ⟨4001, 4129, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_302 :
    b6sh_00_evBoxOk 6 ⟨4129, 4257, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_303 :
    b6sh_00_evBoxOk 6 ⟨4257, 4385, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_304 :
    b6sh_00_evBoxOk 6 ⟨4385, 4513, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_305 :
    b6sh_00_evBoxOk 6 ⟨4513, 4641, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_306 :
    b6sh_00_evBoxOk 6 ⟨4641, 4769, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_307 :
    b6sh_00_evBoxOk 6 ⟨4769, 4897, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_308 :
    b6sh_00_evBoxOk 6 ⟨4897, 5025, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_309 :
    b6sh_00_evBoxOk 6 ⟨5025, 5153, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_310 :
    b6sh_00_evBoxOk 6 ⟨5153, 5281, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_311 :
    b6sh_00_evBoxOk 6 ⟨5281, 5409, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_312 :
    b6sh_00_evBoxOk 6 ⟨5409, 5537, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_313 :
    b6sh_00_evBoxOk 6 ⟨5537, 5665, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_314 :
    b6sh_00_evBoxOk 6 ⟨5665, 5793, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_315 :
    b6sh_00_evBoxOk 6 ⟨5793, 6049, 128, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_316 :
    b6sh_00_evBoxOk 6 ⟨6049, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6sh_00_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_m11 b6sh_00_m12 b6sh_00_m22
      b6sh_00_m11Col b6sh_00_m12Col b6sh_00_m22Col
      b6sh_00_hsI b6sh_00_hσI b6sh_00_heI
      6 48 1
      522 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_m11 b6sh_00_m12 b6sh_00_m22
      b6sh_00_m11Col b6sh_00_m12Col b6sh_00_m22Col
      b6sh_00_hsI b6sh_00_hσI b6sh_00_heI
      6 48 1
      7 1 (b6sh_00_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_59 <|
  hr
private theorem b6sh_00_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_m11 b6sh_00_m12 b6sh_00_m22
      b6sh_00_m11Col b6sh_00_m12Col b6sh_00_m22Col
      b6sh_00_hsI b6sh_00_hσI b6sh_00_heI
      6 48 1
      1195 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_m11 b6sh_00_m12 b6sh_00_m22
      b6sh_00_m11Col b6sh_00_m12Col b6sh_00_m22Col
      b6sh_00_hsI b6sh_00_hσI b6sh_00_heI
      6 48 1
      522 64 (b6sh_00_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_119 <|
  hr
private theorem b6sh_00_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_m11 b6sh_00_m12 b6sh_00_m22
      b6sh_00_m11Col b6sh_00_m12Col b6sh_00_m22Col
      b6sh_00_hsI b6sh_00_hσI b6sh_00_heI
      6 48 1
      1340 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_m11 b6sh_00_m12 b6sh_00_m22
      b6sh_00_m11Col b6sh_00_m12Col b6sh_00_m22Col
      b6sh_00_hsI b6sh_00_hσI b6sh_00_heI
      6 48 1
      1195 128 (b6sh_00_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_179 <|
  hr
private theorem b6sh_00_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_m11 b6sh_00_m12 b6sh_00_m22
      b6sh_00_m11Col b6sh_00_m12Col b6sh_00_m22Col
      b6sh_00_hsI b6sh_00_hσI b6sh_00_heI
      6 48 1
      1609 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_m11 b6sh_00_m12 b6sh_00_m22
      b6sh_00_m11Col b6sh_00_m12Col b6sh_00_m22Col
      b6sh_00_hsI b6sh_00_hσI b6sh_00_heI
      6 48 1
      1340 128 (b6sh_00_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_239 <|
  hr
private theorem b6sh_00_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_m11 b6sh_00_m12 b6sh_00_m22
      b6sh_00_m11Col b6sh_00_m12Col b6sh_00_m22Col
      b6sh_00_hsI b6sh_00_hσI b6sh_00_heI
      6 48 1
      3873 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_m11 b6sh_00_m12 b6sh_00_m22
      b6sh_00_m11Col b6sh_00_m12Col b6sh_00_m22Col
      b6sh_00_hsI b6sh_00_hσI b6sh_00_heI
      6 48 1
      1609 128 (b6sh_00_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_299 <|
  hr
private theorem b6sh_00_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_m11 b6sh_00_m12 b6sh_00_m22
      b6sh_00_m11Col b6sh_00_m12Col b6sh_00_m22Col
      b6sh_00_hsI b6sh_00_hσI b6sh_00_heI
      6 48 1
      3873 128 b6sh_00_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6sh_00_ev6_316 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6sh_00_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_00_m11 b6sh_00_m12 b6sh_00_m22
      b6sh_00_m11Col b6sh_00_m12Col b6sh_00_m22Col
      b6sh_00_hsI b6sh_00_hσI b6sh_00_heI
      6 48 1
      7 1 b6sh_00_ev6_boxes = true :=
  b6sh_00_ev6_ok_s0 <|
  b6sh_00_ev6_ok_s1 <|
  b6sh_00_ev6_ok_s2 <|
  b6sh_00_ev6_ok_s3 <|
  b6sh_00_ev6_ok_s4 <|
  b6sh_00_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
