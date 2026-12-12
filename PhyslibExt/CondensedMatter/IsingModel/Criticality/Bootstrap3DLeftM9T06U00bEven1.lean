/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U00bCore

/-!
# Mixed Even Chunk 1 for `[0.5155,0.516]x[1.396,1.3965]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `m9t06u_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06u_00b_ev2_0 :
    m9t06u_00b_evBoxOk 2 ⟨384, 385, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_1 :
    m9t06u_00b_evBoxOk 2 ⟨385, 387, 128, 23, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_2 :
    m9t06u_00b_evBoxOk 2 ⟨387, 388, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_3 :
    m9t06u_00b_evBoxOk 2 ⟨388, 389, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_4 :
    m9t06u_00b_evBoxOk 2 ⟨389, 390, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_5 :
    m9t06u_00b_evBoxOk 2 ⟨390, 391, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_6 :
    m9t06u_00b_evBoxOk 2 ⟨391, 392, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_7 :
    m9t06u_00b_evBoxOk 2 ⟨392, 393, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_8 :
    m9t06u_00b_evBoxOk 2 ⟨393, 394, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_9 :
    m9t06u_00b_evBoxOk 2 ⟨394, 395, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_10 :
    m9t06u_00b_evBoxOk 2 ⟨395, 396, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_11 :
    m9t06u_00b_evBoxOk 2 ⟨198, 199, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_12 :
    m9t06u_00b_evBoxOk 2 ⟨199, 200, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_13 :
    m9t06u_00b_evBoxOk 2 ⟨200, 201, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_14 :
    m9t06u_00b_evBoxOk 2 ⟨201, 202, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_15 :
    m9t06u_00b_evBoxOk 2 ⟨202, 203, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_16 :
    m9t06u_00b_evBoxOk 2 ⟨203, 205, 64, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_17 :
    m9t06u_00b_evBoxOk 2 ⟨205, 207, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_18 :
    m9t06u_00b_evBoxOk 2 ⟨207, 209, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_19 :
    m9t06u_00b_evBoxOk 2 ⟨209, 211, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_20 :
    m9t06u_00b_evBoxOk 2 ⟨211, 213, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_21 :
    m9t06u_00b_evBoxOk 2 ⟨213, 215, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_22 :
    m9t06u_00b_evBoxOk 2 ⟨215, 217, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_23 :
    m9t06u_00b_evBoxOk 2 ⟨217, 219, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_24 :
    m9t06u_00b_evBoxOk 2 ⟨219, 221, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_25 :
    m9t06u_00b_evBoxOk 2 ⟨221, 223, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_26 :
    m9t06u_00b_evBoxOk 2 ⟨223, 225, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_27 :
    m9t06u_00b_evBoxOk 2 ⟨225, 227, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_28 :
    m9t06u_00b_evBoxOk 2 ⟨227, 229, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_29 :
    m9t06u_00b_evBoxOk 2 ⟨229, 231, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_30 :
    m9t06u_00b_evBoxOk 2 ⟨231, 233, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_31 :
    m9t06u_00b_evBoxOk 2 ⟨233, 235, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_32 :
    m9t06u_00b_evBoxOk 2 ⟨235, 237, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_33 :
    m9t06u_00b_evBoxOk 2 ⟨237, 239, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_34 :
    m9t06u_00b_evBoxOk 2 ⟨239, 241, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_35 :
    m9t06u_00b_evBoxOk 2 ⟨241, 243, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_36 :
    m9t06u_00b_evBoxOk 2 ⟨243, 245, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_37 :
    m9t06u_00b_evBoxOk 2 ⟨245, 247, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_38 :
    m9t06u_00b_evBoxOk 2 ⟨247, 249, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_39 :
    m9t06u_00b_evBoxOk 2 ⟨249, 250, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_40 :
    m9t06u_00b_evBoxOk 2 ⟨250, 251, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_41 :
    m9t06u_00b_evBoxOk 2 ⟨251, 252, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_42 :
    m9t06u_00b_evBoxOk 2 ⟨252, 253, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_43 :
    m9t06u_00b_evBoxOk 2 ⟨253, 254, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_44 :
    m9t06u_00b_evBoxOk 2 ⟨254, 255, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_45 :
    m9t06u_00b_evBoxOk 2 ⟨255, 256, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_46 :
    m9t06u_00b_evBoxOk 2 ⟨256, 257, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_47 :
    m9t06u_00b_evBoxOk 2 ⟨257, 258, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_48 :
    m9t06u_00b_evBoxOk 2 ⟨258, 259, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_49 :
    m9t06u_00b_evBoxOk 2 ⟨259, 260, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_50 :
    m9t06u_00b_evBoxOk 2 ⟨260, 261, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_51 :
    m9t06u_00b_evBoxOk 2 ⟨261, 262, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_52 :
    m9t06u_00b_evBoxOk 2 ⟨524, 525, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_53 :
    m9t06u_00b_evBoxOk 2 ⟨525, 526, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_54 :
    m9t06u_00b_evBoxOk 2 ⟨526, 527, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_55 :
    m9t06u_00b_evBoxOk 2 ⟨527, 528, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_56 :
    m9t06u_00b_evBoxOk 2 ⟨528, 529, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_57 :
    m9t06u_00b_evBoxOk 2 ⟨529, 530, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_58 :
    m9t06u_00b_evBoxOk 2 ⟨530, 531, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_59 :
    m9t06u_00b_evBoxOk 2 ⟨531, 532, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_60 :
    m9t06u_00b_evBoxOk 2 ⟨532, 533, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_61 :
    m9t06u_00b_evBoxOk 2 ⟨533, 534, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_62 :
    m9t06u_00b_evBoxOk 2 ⟨534, 535, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_63 :
    m9t06u_00b_evBoxOk 2 ⟨535, 536, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_64 :
    m9t06u_00b_evBoxOk 2 ⟨536, 537, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_65 :
    m9t06u_00b_evBoxOk 2 ⟨537, 538, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_66 :
    m9t06u_00b_evBoxOk 2 ⟨538, 539, 128, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_67 :
    m9t06u_00b_evBoxOk 2 ⟨1078, 1079, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_68 :
    m9t06u_00b_evBoxOk 2 ⟨1079, 1080, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_69 :
    m9t06u_00b_evBoxOk 2 ⟨1080, 1081, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_70 :
    m9t06u_00b_evBoxOk 2 ⟨1081, 1082, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_71 :
    m9t06u_00b_evBoxOk 2 ⟨1082, 1083, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_72 :
    m9t06u_00b_evBoxOk 2 ⟨1083, 1084, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_73 :
    m9t06u_00b_evBoxOk 2 ⟨1084, 1085, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_74 :
    m9t06u_00b_evBoxOk 2 ⟨1085, 1086, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_75 :
    m9t06u_00b_evBoxOk 2 ⟨1086, 1087, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_76 :
    m9t06u_00b_evBoxOk 2 ⟨1087, 1088, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_77 :
    m9t06u_00b_evBoxOk 2 ⟨1088, 1089, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_78 :
    m9t06u_00b_evBoxOk 2 ⟨1089, 1090, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_79 :
    m9t06u_00b_evBoxOk 2 ⟨1090, 1091, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_80 :
    m9t06u_00b_evBoxOk 2 ⟨1091, 1093, 256, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_81 :
    m9t06u_00b_evBoxOk 2 ⟨1093, 1095, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_82 :
    m9t06u_00b_evBoxOk 2 ⟨1095, 1097, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_83 :
    m9t06u_00b_evBoxOk 2 ⟨1097, 1099, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_84 :
    m9t06u_00b_evBoxOk 2 ⟨1099, 1101, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_85 :
    m9t06u_00b_evBoxOk 2 ⟨1101, 1103, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_86 :
    m9t06u_00b_evBoxOk 2 ⟨1103, 1105, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_87 :
    m9t06u_00b_evBoxOk 2 ⟨1105, 1107, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_88 :
    m9t06u_00b_evBoxOk 2 ⟨1107, 1109, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_89 :
    m9t06u_00b_evBoxOk 2 ⟨1109, 1111, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_90 :
    m9t06u_00b_evBoxOk 2 ⟨1111, 1113, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_91 :
    m9t06u_00b_evBoxOk 2 ⟨1113, 1115, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_92 :
    m9t06u_00b_evBoxOk 2 ⟨1115, 1117, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_93 :
    m9t06u_00b_evBoxOk 2 ⟨1117, 1119, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_94 :
    m9t06u_00b_evBoxOk 2 ⟨1119, 1121, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_95 :
    m9t06u_00b_evBoxOk 2 ⟨1121, 1123, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_96 :
    m9t06u_00b_evBoxOk 2 ⟨1123, 1125, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_97 :
    m9t06u_00b_evBoxOk 2 ⟨1125, 1127, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_98 :
    m9t06u_00b_evBoxOk 2 ⟨1127, 1131, 256, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_99 :
    m9t06u_00b_evBoxOk 2 ⟨1131, 1135, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_100 :
    m9t06u_00b_evBoxOk 2 ⟨1135, 1139, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_101 :
    m9t06u_00b_evBoxOk 2 ⟨1139, 1143, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_102 :
    m9t06u_00b_evBoxOk 2 ⟨1143, 1147, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_103 :
    m9t06u_00b_evBoxOk 2 ⟨1147, 1151, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_104 :
    m9t06u_00b_evBoxOk 2 ⟨1151, 1155, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_105 :
    m9t06u_00b_evBoxOk 2 ⟨1155, 1159, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_106 :
    m9t06u_00b_evBoxOk 2 ⟨1159, 1163, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_107 :
    m9t06u_00b_evBoxOk 2 ⟨1163, 1167, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_108 :
    m9t06u_00b_evBoxOk 2 ⟨1167, 1171, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_109 :
    m9t06u_00b_evBoxOk 2 ⟨1171, 1175, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_110 :
    m9t06u_00b_evBoxOk 2 ⟨1175, 1179, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_111 :
    m9t06u_00b_evBoxOk 2 ⟨1179, 1183, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_112 :
    m9t06u_00b_evBoxOk 2 ⟨1183, 1187, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_113 :
    m9t06u_00b_evBoxOk 2 ⟨1187, 1191, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_114 :
    m9t06u_00b_evBoxOk 2 ⟨1191, 1195, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_115 :
    m9t06u_00b_evBoxOk 2 ⟨1195, 1199, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_116 :
    m9t06u_00b_evBoxOk 2 ⟨1199, 1203, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_117 :
    m9t06u_00b_evBoxOk 2 ⟨1203, 1207, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_118 :
    m9t06u_00b_evBoxOk 2 ⟨1207, 1211, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_119 :
    m9t06u_00b_evBoxOk 2 ⟨1211, 1215, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_120 :
    m9t06u_00b_evBoxOk 2 ⟨1215, 1219, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_121 :
    m9t06u_00b_evBoxOk 2 ⟨1219, 1223, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_122 :
    m9t06u_00b_evBoxOk 2 ⟨1223, 1227, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_123 :
    m9t06u_00b_evBoxOk 2 ⟨1227, 1231, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_124 :
    m9t06u_00b_evBoxOk 2 ⟨1231, 1235, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_125 :
    m9t06u_00b_evBoxOk 2 ⟨1235, 1239, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_126 :
    m9t06u_00b_evBoxOk 2 ⟨1239, 1243, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_127 :
    m9t06u_00b_evBoxOk 2 ⟨1243, 1247, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_128 :
    m9t06u_00b_evBoxOk 2 ⟨1247, 1251, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_129 :
    m9t06u_00b_evBoxOk 2 ⟨1251, 1253, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_130 :
    m9t06u_00b_evBoxOk 2 ⟨1253, 1255, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_131 :
    m9t06u_00b_evBoxOk 2 ⟨1255, 1257, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_132 :
    m9t06u_00b_evBoxOk 2 ⟨1257, 1259, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_133 :
    m9t06u_00b_evBoxOk 2 ⟨1259, 1261, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_134 :
    m9t06u_00b_evBoxOk 2 ⟨1261, 1263, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_135 :
    m9t06u_00b_evBoxOk 2 ⟨1263, 1265, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_136 :
    m9t06u_00b_evBoxOk 2 ⟨1265, 1267, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_137 :
    m9t06u_00b_evBoxOk 2 ⟨1267, 1269, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_138 :
    m9t06u_00b_evBoxOk 2 ⟨1269, 1271, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_139 :
    m9t06u_00b_evBoxOk 2 ⟨1271, 1273, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_140 :
    m9t06u_00b_evBoxOk 2 ⟨1273, 1275, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_141 :
    m9t06u_00b_evBoxOk 2 ⟨1275, 1277, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_142 :
    m9t06u_00b_evBoxOk 2 ⟨1277, 1279, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_143 :
    m9t06u_00b_evBoxOk 2 ⟨1279, 1281, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_144 :
    m9t06u_00b_evBoxOk 2 ⟨1281, 1283, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_145 :
    m9t06u_00b_evBoxOk 2 ⟨1283, 1285, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_146 :
    m9t06u_00b_evBoxOk 2 ⟨1285, 1287, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_147 :
    m9t06u_00b_evBoxOk 2 ⟨1287, 1289, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_148 :
    m9t06u_00b_evBoxOk 2 ⟨1289, 1291, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_149 :
    m9t06u_00b_evBoxOk 2 ⟨1291, 1293, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_150 :
    m9t06u_00b_evBoxOk 2 ⟨1293, 1295, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_151 :
    m9t06u_00b_evBoxOk 2 ⟨1295, 1297, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_152 :
    m9t06u_00b_evBoxOk 2 ⟨1297, 1299, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_153 :
    m9t06u_00b_evBoxOk 2 ⟨1299, 1301, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_154 :
    m9t06u_00b_evBoxOk 2 ⟨1301, 1303, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_155 :
    m9t06u_00b_evBoxOk 2 ⟨1303, 1305, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_156 :
    m9t06u_00b_evBoxOk 2 ⟨1305, 1309, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_157 :
    m9t06u_00b_evBoxOk 2 ⟨1309, 1313, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_158 :
    m9t06u_00b_evBoxOk 2 ⟨1313, 1317, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_159 :
    m9t06u_00b_evBoxOk 2 ⟨1317, 1321, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_160 :
    m9t06u_00b_evBoxOk 2 ⟨1321, 1325, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_161 :
    m9t06u_00b_evBoxOk 2 ⟨1325, 1329, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_162 :
    m9t06u_00b_evBoxOk 2 ⟨1329, 1333, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_163 :
    m9t06u_00b_evBoxOk 2 ⟨1333, 1337, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_164 :
    m9t06u_00b_evBoxOk 2 ⟨1337, 1341, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_165 :
    m9t06u_00b_evBoxOk 2 ⟨1341, 1345, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_166 :
    m9t06u_00b_evBoxOk 2 ⟨1345, 1349, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_167 :
    m9t06u_00b_evBoxOk 2 ⟨1349, 1353, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_168 :
    m9t06u_00b_evBoxOk 2 ⟨1353, 1357, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_169 :
    m9t06u_00b_evBoxOk 2 ⟨1357, 1361, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_170 :
    m9t06u_00b_evBoxOk 2 ⟨1361, 1365, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_171 :
    m9t06u_00b_evBoxOk 2 ⟨1365, 1369, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_172 :
    m9t06u_00b_evBoxOk 2 ⟨1369, 1373, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_173 :
    m9t06u_00b_evBoxOk 2 ⟨1373, 1377, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_174 :
    m9t06u_00b_evBoxOk 2 ⟨1377, 1381, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_175 :
    m9t06u_00b_evBoxOk 2 ⟨1381, 1385, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_176 :
    m9t06u_00b_evBoxOk 2 ⟨1385, 1389, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_177 :
    m9t06u_00b_evBoxOk 2 ⟨1389, 1393, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_178 :
    m9t06u_00b_evBoxOk 2 ⟨1393, 1397, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_179 :
    m9t06u_00b_evBoxOk 2 ⟨1397, 1401, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_180 :
    m9t06u_00b_evBoxOk 2 ⟨1401, 1405, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_181 :
    m9t06u_00b_evBoxOk 2 ⟨1405, 1409, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_182 :
    m9t06u_00b_evBoxOk 2 ⟨1409, 1413, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_183 :
    m9t06u_00b_evBoxOk 2 ⟨1413, 1417, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_184 :
    m9t06u_00b_evBoxOk 2 ⟨1417, 1419, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_185 :
    m9t06u_00b_evBoxOk 2 ⟨1419, 1421, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_186 :
    m9t06u_00b_evBoxOk 2 ⟨1421, 1423, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_187 :
    m9t06u_00b_evBoxOk 2 ⟨1423, 1425, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_188 :
    m9t06u_00b_evBoxOk 2 ⟨1425, 1427, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_189 :
    m9t06u_00b_evBoxOk 2 ⟨1427, 1429, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_190 :
    m9t06u_00b_evBoxOk 2 ⟨1429, 1431, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_191 :
    m9t06u_00b_evBoxOk 2 ⟨1431, 1433, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_192 :
    m9t06u_00b_evBoxOk 2 ⟨1433, 1435, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_193 :
    m9t06u_00b_evBoxOk 2 ⟨1435, 1437, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_194 :
    m9t06u_00b_evBoxOk 2 ⟨1437, 1439, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_195 :
    m9t06u_00b_evBoxOk 2 ⟨1439, 1441, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_196 :
    m9t06u_00b_evBoxOk 2 ⟨1441, 1443, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_197 :
    m9t06u_00b_evBoxOk 2 ⟨1443, 1445, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_198 :
    m9t06u_00b_evBoxOk 2 ⟨1445, 1447, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_199 :
    m9t06u_00b_evBoxOk 2 ⟨1447, 1449, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_200 :
    m9t06u_00b_evBoxOk 2 ⟨1449, 1451, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_201 :
    m9t06u_00b_evBoxOk 2 ⟨1451, 1453, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_202 :
    m9t06u_00b_evBoxOk 2 ⟨1453, 1455, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_203 :
    m9t06u_00b_evBoxOk 2 ⟨1455, 1457, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_204 :
    m9t06u_00b_evBoxOk 2 ⟨1457, 1459, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_205 :
    m9t06u_00b_evBoxOk 2 ⟨1459, 1461, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_206 :
    m9t06u_00b_evBoxOk 2 ⟨1461, 1463, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_207 :
    m9t06u_00b_evBoxOk 2 ⟨1463, 1465, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_208 :
    m9t06u_00b_evBoxOk 2 ⟨1465, 1467, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_209 :
    m9t06u_00b_evBoxOk 2 ⟨1467, 1469, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_210 :
    m9t06u_00b_evBoxOk 2 ⟨1469, 1471, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_211 :
    m9t06u_00b_evBoxOk 2 ⟨1471, 1473, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_212 :
    m9t06u_00b_evBoxOk 2 ⟨1473, 1475, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_213 :
    m9t06u_00b_evBoxOk 2 ⟨1475, 1477, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_214 :
    m9t06u_00b_evBoxOk 2 ⟨1477, 1479, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_215 :
    m9t06u_00b_evBoxOk 2 ⟨1479, 1481, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_216 :
    m9t06u_00b_evBoxOk 2 ⟨1481, 1483, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_217 :
    m9t06u_00b_evBoxOk 2 ⟨1483, 1485, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_218 :
    m9t06u_00b_evBoxOk 2 ⟨1485, 1487, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_219 :
    m9t06u_00b_evBoxOk 2 ⟨1487, 1489, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_220 :
    m9t06u_00b_evBoxOk 2 ⟨1489, 1491, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_221 :
    m9t06u_00b_evBoxOk 2 ⟨1491, 1493, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_222 :
    m9t06u_00b_evBoxOk 2 ⟨1493, 1495, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_223 :
    m9t06u_00b_evBoxOk 2 ⟨1495, 1497, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_224 :
    m9t06u_00b_evBoxOk 2 ⟨1497, 1499, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_225 :
    m9t06u_00b_evBoxOk 2 ⟨1499, 1501, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_226 :
    m9t06u_00b_evBoxOk 2 ⟨1501, 1503, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_227 :
    m9t06u_00b_evBoxOk 2 ⟨1503, 1505, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_228 :
    m9t06u_00b_evBoxOk 2 ⟨1505, 1509, 256, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_229 :
    m9t06u_00b_evBoxOk 2 ⟨1509, 1513, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_230 :
    m9t06u_00b_evBoxOk 2 ⟨1513, 1517, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_231 :
    m9t06u_00b_evBoxOk 2 ⟨1517, 1521, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_232 :
    m9t06u_00b_evBoxOk 2 ⟨1521, 1525, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_233 :
    m9t06u_00b_evBoxOk 2 ⟨1525, 1529, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_234 :
    m9t06u_00b_evBoxOk 2 ⟨1529, 1533, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_235 :
    m9t06u_00b_evBoxOk 2 ⟨1533, 1537, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_236 :
    m9t06u_00b_evBoxOk 2 ⟨1537, 1541, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_237 :
    m9t06u_00b_evBoxOk 2 ⟨1541, 1545, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_238 :
    m9t06u_00b_evBoxOk 2 ⟨1545, 1549, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_239 :
    m9t06u_00b_evBoxOk 2 ⟨1549, 1553, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_240 :
    m9t06u_00b_evBoxOk 2 ⟨1553, 1557, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_241 :
    m9t06u_00b_evBoxOk 2 ⟨1557, 1561, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_242 :
    m9t06u_00b_evBoxOk 2 ⟨1561, 1565, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_243 :
    m9t06u_00b_evBoxOk 2 ⟨1565, 1569, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_244 :
    m9t06u_00b_evBoxOk 2 ⟨1569, 1573, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_245 :
    m9t06u_00b_evBoxOk 2 ⟨1573, 1577, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_246 :
    m9t06u_00b_evBoxOk 2 ⟨1577, 1581, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_247 :
    m9t06u_00b_evBoxOk 2 ⟨1581, 1585, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_248 :
    m9t06u_00b_evBoxOk 2 ⟨1585, 1589, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_249 :
    m9t06u_00b_evBoxOk 2 ⟨1589, 1593, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_250 :
    m9t06u_00b_evBoxOk 2 ⟨1593, 1601, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_251 :
    m9t06u_00b_evBoxOk 2 ⟨1601, 1609, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_252 :
    m9t06u_00b_evBoxOk 2 ⟨1609, 1617, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_253 :
    m9t06u_00b_evBoxOk 2 ⟨1617, 1625, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_254 :
    m9t06u_00b_evBoxOk 2 ⟨1625, 1633, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_255 :
    m9t06u_00b_evBoxOk 2 ⟨1633, 1641, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_256 :
    m9t06u_00b_evBoxOk 2 ⟨1641, 1649, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_257 :
    m9t06u_00b_evBoxOk 2 ⟨1649, 1657, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_258 :
    m9t06u_00b_evBoxOk 2 ⟨1657, 1665, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_259 :
    m9t06u_00b_evBoxOk 2 ⟨1665, 1673, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_260 :
    m9t06u_00b_evBoxOk 2 ⟨1673, 1681, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_261 :
    m9t06u_00b_evBoxOk 2 ⟨1681, 1689, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_262 :
    m9t06u_00b_evBoxOk 2 ⟨1689, 1697, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_263 :
    m9t06u_00b_evBoxOk 2 ⟨1697, 1705, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_264 :
    m9t06u_00b_evBoxOk 2 ⟨1705, 1713, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_265 :
    m9t06u_00b_evBoxOk 2 ⟨1713, 1721, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_266 :
    m9t06u_00b_evBoxOk 2 ⟨1721, 1729, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_267 :
    m9t06u_00b_evBoxOk 2 ⟨1729, 1737, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_268 :
    m9t06u_00b_evBoxOk 2 ⟨1737, 1745, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_269 :
    m9t06u_00b_evBoxOk 2 ⟨1745, 1753, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_270 :
    m9t06u_00b_evBoxOk 2 ⟨1753, 1761, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_271 :
    m9t06u_00b_evBoxOk 2 ⟨1761, 1769, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_272 :
    m9t06u_00b_evBoxOk 2 ⟨1769, 1777, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_273 :
    m9t06u_00b_evBoxOk 2 ⟨1777, 1785, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_274 :
    m9t06u_00b_evBoxOk 2 ⟨1785, 1793, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_275 :
    m9t06u_00b_evBoxOk 2 ⟨1793, 1801, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_276 :
    m9t06u_00b_evBoxOk 2 ⟨1801, 1809, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_277 :
    m9t06u_00b_evBoxOk 2 ⟨1809, 1817, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_278 :
    m9t06u_00b_evBoxOk 2 ⟨1817, 1825, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_279 :
    m9t06u_00b_evBoxOk 2 ⟨1825, 1833, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_280 :
    m9t06u_00b_evBoxOk 2 ⟨1833, 1849, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_281 :
    m9t06u_00b_evBoxOk 2 ⟨1849, 1865, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_282 :
    m9t06u_00b_evBoxOk 2 ⟨1865, 1881, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_283 :
    m9t06u_00b_evBoxOk 2 ⟨1881, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_284 :
    m9t06u_00b_evBoxOk 2 ⟨1897, 1913, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_285 :
    m9t06u_00b_evBoxOk 2 ⟨1913, 1929, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_286 :
    m9t06u_00b_evBoxOk 2 ⟨1929, 1945, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_287 :
    m9t06u_00b_evBoxOk 2 ⟨1945, 1961, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_288 :
    m9t06u_00b_evBoxOk 2 ⟨1961, 1977, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_289 :
    m9t06u_00b_evBoxOk 2 ⟨1977, 1993, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_290 :
    m9t06u_00b_evBoxOk 2 ⟨1993, 2009, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_291 :
    m9t06u_00b_evBoxOk 2 ⟨2009, 2025, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_292 :
    m9t06u_00b_evBoxOk 2 ⟨2025, 2041, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_293 :
    m9t06u_00b_evBoxOk 2 ⟨2041, 2049, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_294 :
    m9t06u_00b_evBoxOk 2 ⟨2049, 2057, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_295 :
    m9t06u_00b_evBoxOk 2 ⟨2057, 2065, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_296 :
    m9t06u_00b_evBoxOk 2 ⟨2065, 2073, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_297 :
    m9t06u_00b_evBoxOk 2 ⟨2073, 2081, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_298 :
    m9t06u_00b_evBoxOk 2 ⟨2081, 2089, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_299 :
    m9t06u_00b_evBoxOk 2 ⟨2089, 2097, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_300 :
    m9t06u_00b_evBoxOk 2 ⟨2097, 2105, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_301 :
    m9t06u_00b_evBoxOk 2 ⟨2105, 2113, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_302 :
    m9t06u_00b_evBoxOk 2 ⟨2113, 2121, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_303 :
    m9t06u_00b_evBoxOk 2 ⟨2121, 2129, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_304 :
    m9t06u_00b_evBoxOk 2 ⟨2129, 2137, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_305 :
    m9t06u_00b_evBoxOk 2 ⟨2137, 2145, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_306 :
    m9t06u_00b_evBoxOk 2 ⟨2145, 2153, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_307 :
    m9t06u_00b_evBoxOk 2 ⟨2153, 2161, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_308 :
    m9t06u_00b_evBoxOk 2 ⟨2161, 2169, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_309 :
    m9t06u_00b_evBoxOk 2 ⟨2169, 2177, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_310 :
    m9t06u_00b_evBoxOk 2 ⟨2177, 2185, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_311 :
    m9t06u_00b_evBoxOk 2 ⟨2185, 2193, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_312 :
    m9t06u_00b_evBoxOk 2 ⟨2193, 2201, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_313 :
    m9t06u_00b_evBoxOk 2 ⟨2201, 2209, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_314 :
    m9t06u_00b_evBoxOk 2 ⟨2209, 2217, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_315 :
    m9t06u_00b_evBoxOk 2 ⟨2217, 2225, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_316 :
    m9t06u_00b_evBoxOk 2 ⟨2225, 2233, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_317 :
    m9t06u_00b_evBoxOk 2 ⟨2233, 2241, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_318 :
    m9t06u_00b_evBoxOk 2 ⟨2241, 2249, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_319 :
    m9t06u_00b_evBoxOk 2 ⟨2249, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_320 :
    m9t06u_00b_evBoxOk 2 ⟨2257, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_321 :
    m9t06u_00b_evBoxOk 2 ⟨2265, 2273, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_322 :
    m9t06u_00b_evBoxOk 2 ⟨2273, 2281, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_323 :
    m9t06u_00b_evBoxOk 2 ⟨2281, 2289, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_324 :
    m9t06u_00b_evBoxOk 2 ⟨2289, 2297, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_325 :
    m9t06u_00b_evBoxOk 2 ⟨2297, 2305, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_326 :
    m9t06u_00b_evBoxOk 2 ⟨2305, 2313, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_327 :
    m9t06u_00b_evBoxOk 2 ⟨2313, 2321, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_328 :
    m9t06u_00b_evBoxOk 2 ⟨2321, 2329, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_329 :
    m9t06u_00b_evBoxOk 2 ⟨2329, 2337, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_330 :
    m9t06u_00b_evBoxOk 2 ⟨2337, 2345, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_331 :
    m9t06u_00b_evBoxOk 2 ⟨2345, 2353, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_332 :
    m9t06u_00b_evBoxOk 2 ⟨2353, 2361, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_333 :
    m9t06u_00b_evBoxOk 2 ⟨2361, 2369, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_334 :
    m9t06u_00b_evBoxOk 2 ⟨2369, 2377, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_335 :
    m9t06u_00b_evBoxOk 2 ⟨2377, 2381, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_336 :
    m9t06u_00b_evBoxOk 2 ⟨2381, 2385, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_337 :
    m9t06u_00b_evBoxOk 2 ⟨2385, 2389, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_338 :
    m9t06u_00b_evBoxOk 2 ⟨2389, 2393, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_339 :
    m9t06u_00b_evBoxOk 2 ⟨2393, 2397, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_340 :
    m9t06u_00b_evBoxOk 2 ⟨2397, 2401, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_341 :
    m9t06u_00b_evBoxOk 2 ⟨2401, 2405, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_342 :
    m9t06u_00b_evBoxOk 2 ⟨2405, 2409, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_343 :
    m9t06u_00b_evBoxOk 2 ⟨2409, 2413, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_344 :
    m9t06u_00b_evBoxOk 2 ⟨2413, 2417, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_345 :
    m9t06u_00b_evBoxOk 2 ⟨2417, 2421, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_346 :
    m9t06u_00b_evBoxOk 2 ⟨2421, 2425, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_347 :
    m9t06u_00b_evBoxOk 2 ⟨2425, 2429, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_348 :
    m9t06u_00b_evBoxOk 2 ⟨2429, 2433, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_349 :
    m9t06u_00b_evBoxOk 2 ⟨2433, 2437, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_350 :
    m9t06u_00b_evBoxOk 2 ⟨2437, 2441, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_351 :
    m9t06u_00b_evBoxOk 2 ⟨2441, 2445, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_352 :
    m9t06u_00b_evBoxOk 2 ⟨2445, 2449, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_353 :
    m9t06u_00b_evBoxOk 2 ⟨2449, 2453, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_354 :
    m9t06u_00b_evBoxOk 2 ⟨2453, 2455, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_355 :
    m9t06u_00b_evBoxOk 2 ⟨2455, 2457, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_356 :
    m9t06u_00b_evBoxOk 2 ⟨2457, 2459, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_357 :
    m9t06u_00b_evBoxOk 2 ⟨2459, 2461, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_358 :
    m9t06u_00b_evBoxOk 2 ⟨2461, 2463, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_359 :
    m9t06u_00b_evBoxOk 2 ⟨2463, 2465, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_360 :
    m9t06u_00b_evBoxOk 2 ⟨2465, 2467, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_361 :
    m9t06u_00b_evBoxOk 2 ⟨2467, 2469, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_362 :
    m9t06u_00b_evBoxOk 2 ⟨2469, 2471, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_363 :
    m9t06u_00b_evBoxOk 2 ⟨2471, 2473, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_364 :
    m9t06u_00b_evBoxOk 2 ⟨2473, 2475, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_365 :
    m9t06u_00b_evBoxOk 2 ⟨2475, 2477, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_366 :
    m9t06u_00b_evBoxOk 2 ⟨2477, 2479, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_367 :
    m9t06u_00b_evBoxOk 2 ⟨2479, 2481, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_368 :
    m9t06u_00b_evBoxOk 2 ⟨2481, 2483, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_369 :
    m9t06u_00b_evBoxOk 2 ⟨2483, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_370 :
    m9t06u_00b_evBoxOk 2 ⟨2485, 2487, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_371 :
    m9t06u_00b_evBoxOk 2 ⟨2487, 2489, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_372 :
    m9t06u_00b_evBoxOk 2 ⟨2489, 2491, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_373 :
    m9t06u_00b_evBoxOk 2 ⟨2491, 2493, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_374 :
    m9t06u_00b_evBoxOk 2 ⟨2493, 2495, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_375 :
    m9t06u_00b_evBoxOk 2 ⟨2495, 2497, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_376 :
    m9t06u_00b_evBoxOk 2 ⟨2497, 2499, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_377 :
    m9t06u_00b_evBoxOk 2 ⟨2499, 2501, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_378 :
    m9t06u_00b_evBoxOk 2 ⟨2501, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_379 :
    m9t06u_00b_evBoxOk 2 ⟨2503, 2505, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_380 :
    m9t06u_00b_evBoxOk 2 ⟨2505, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_381 :
    m9t06u_00b_evBoxOk 2 ⟨2507, 2509, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_382 :
    m9t06u_00b_evBoxOk 2 ⟨2509, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_383 :
    m9t06u_00b_evBoxOk 2 ⟨2511, 2513, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_384 :
    m9t06u_00b_evBoxOk 2 ⟨2513, 2517, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_385 :
    m9t06u_00b_evBoxOk 2 ⟨2517, 2521, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_386 :
    m9t06u_00b_evBoxOk 2 ⟨2521, 2525, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_387 :
    m9t06u_00b_evBoxOk 2 ⟨2525, 2529, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_388 :
    m9t06u_00b_evBoxOk 2 ⟨2529, 2533, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_389 :
    m9t06u_00b_evBoxOk 2 ⟨2533, 2537, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_390 :
    m9t06u_00b_evBoxOk 2 ⟨2537, 2541, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_391 :
    m9t06u_00b_evBoxOk 2 ⟨2541, 2545, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_392 :
    m9t06u_00b_evBoxOk 2 ⟨2545, 2549, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_393 :
    m9t06u_00b_evBoxOk 2 ⟨2549, 2553, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_394 :
    m9t06u_00b_evBoxOk 2 ⟨2553, 2557, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_395 :
    m9t06u_00b_evBoxOk 2 ⟨2557, 2561, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_396 :
    m9t06u_00b_evBoxOk 2 ⟨2561, 2565, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_397 :
    m9t06u_00b_evBoxOk 2 ⟨2565, 2569, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_398 :
    m9t06u_00b_evBoxOk 2 ⟨2569, 2573, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_399 :
    m9t06u_00b_evBoxOk 2 ⟨2573, 2577, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_400 :
    m9t06u_00b_evBoxOk 2 ⟨2577, 2581, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_401 :
    m9t06u_00b_evBoxOk 2 ⟨2581, 2585, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_402 :
    m9t06u_00b_evBoxOk 2 ⟨2585, 2589, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_403 :
    m9t06u_00b_evBoxOk 2 ⟨2589, 2593, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_404 :
    m9t06u_00b_evBoxOk 2 ⟨2593, 2597, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_405 :
    m9t06u_00b_evBoxOk 2 ⟨2597, 2601, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_406 :
    m9t06u_00b_evBoxOk 2 ⟨2601, 2605, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_407 :
    m9t06u_00b_evBoxOk 2 ⟨2605, 2613, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_408 :
    m9t06u_00b_evBoxOk 2 ⟨2613, 2621, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_409 :
    m9t06u_00b_evBoxOk 2 ⟨2621, 2629, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_410 :
    m9t06u_00b_evBoxOk 2 ⟨2629, 2637, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_411 :
    m9t06u_00b_evBoxOk 2 ⟨2637, 2645, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_412 :
    m9t06u_00b_evBoxOk 2 ⟨2645, 2653, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_413 :
    m9t06u_00b_evBoxOk 2 ⟨2653, 2661, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_414 :
    m9t06u_00b_evBoxOk 2 ⟨2661, 2669, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_415 :
    m9t06u_00b_evBoxOk 2 ⟨2669, 2677, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_416 :
    m9t06u_00b_evBoxOk 2 ⟨2677, 2685, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_417 :
    m9t06u_00b_evBoxOk 2 ⟨2685, 2693, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_418 :
    m9t06u_00b_evBoxOk 2 ⟨2693, 2701, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_419 :
    m9t06u_00b_evBoxOk 2 ⟨2701, 2709, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_420 :
    m9t06u_00b_evBoxOk 2 ⟨2709, 2717, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_421 :
    m9t06u_00b_evBoxOk 2 ⟨2717, 2725, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_422 :
    m9t06u_00b_evBoxOk 2 ⟨2725, 2733, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_423 :
    m9t06u_00b_evBoxOk 2 ⟨2733, 2741, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_424 :
    m9t06u_00b_evBoxOk 2 ⟨2741, 2749, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_425 :
    m9t06u_00b_evBoxOk 2 ⟨2749, 2757, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_426 :
    m9t06u_00b_evBoxOk 2 ⟨2757, 2765, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_427 :
    m9t06u_00b_evBoxOk 2 ⟨2765, 2773, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_428 :
    m9t06u_00b_evBoxOk 2 ⟨2773, 2781, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_429 :
    m9t06u_00b_evBoxOk 2 ⟨2781, 2789, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_430 :
    m9t06u_00b_evBoxOk 2 ⟨2789, 2797, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_431 :
    m9t06u_00b_evBoxOk 2 ⟨2797, 2805, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_432 :
    m9t06u_00b_evBoxOk 2 ⟨2805, 2813, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_433 :
    m9t06u_00b_evBoxOk 2 ⟨2813, 2821, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_434 :
    m9t06u_00b_evBoxOk 2 ⟨2821, 2829, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_435 :
    m9t06u_00b_evBoxOk 2 ⟨2829, 2837, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_436 :
    m9t06u_00b_evBoxOk 2 ⟨2837, 2845, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_437 :
    m9t06u_00b_evBoxOk 2 ⟨2845, 2853, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_438 :
    m9t06u_00b_evBoxOk 2 ⟨2853, 2869, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_439 :
    m9t06u_00b_evBoxOk 2 ⟨2869, 2885, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_440 :
    m9t06u_00b_evBoxOk 2 ⟨2885, 2901, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_441 :
    m9t06u_00b_evBoxOk 2 ⟨2901, 2917, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_442 :
    m9t06u_00b_evBoxOk 2 ⟨2917, 2933, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_443 :
    m9t06u_00b_evBoxOk 2 ⟨2933, 2949, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_444 :
    m9t06u_00b_evBoxOk 2 ⟨2949, 2965, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_445 :
    m9t06u_00b_evBoxOk 2 ⟨2965, 2981, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_446 :
    m9t06u_00b_evBoxOk 2 ⟨2981, 2997, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_447 :
    m9t06u_00b_evBoxOk 2 ⟨2997, 3013, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_448 :
    m9t06u_00b_evBoxOk 2 ⟨3013, 3029, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_449 :
    m9t06u_00b_evBoxOk 2 ⟨3029, 3045, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_450 :
    m9t06u_00b_evBoxOk 2 ⟨3045, 3061, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_451 :
    m9t06u_00b_evBoxOk 2 ⟨3061, 3077, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_452 :
    m9t06u_00b_evBoxOk 2 ⟨3077, 3093, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_453 :
    m9t06u_00b_evBoxOk 2 ⟨3093, 3109, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_454 :
    m9t06u_00b_evBoxOk 2 ⟨3109, 3125, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_455 :
    m9t06u_00b_evBoxOk 2 ⟨3125, 3141, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_456 :
    m9t06u_00b_evBoxOk 2 ⟨3141, 3157, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_457 :
    m9t06u_00b_evBoxOk 2 ⟨3157, 3173, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_458 :
    m9t06u_00b_evBoxOk 2 ⟨3173, 3189, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_459 :
    m9t06u_00b_evBoxOk 2 ⟨3189, 3205, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_460 :
    m9t06u_00b_evBoxOk 2 ⟨3205, 3221, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_461 :
    m9t06u_00b_evBoxOk 2 ⟨3221, 3237, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_462 :
    m9t06u_00b_evBoxOk 2 ⟨3237, 3253, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_463 :
    m9t06u_00b_evBoxOk 2 ⟨3253, 3269, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_464 :
    m9t06u_00b_evBoxOk 2 ⟨3269, 3285, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_465 :
    m9t06u_00b_evBoxOk 2 ⟨3285, 3301, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_466 :
    m9t06u_00b_evBoxOk 2 ⟨3301, 3333, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_467 :
    m9t06u_00b_evBoxOk 2 ⟨3333, 3365, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_468 :
    m9t06u_00b_evBoxOk 2 ⟨3365, 3397, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_469 :
    m9t06u_00b_evBoxOk 2 ⟨3397, 3429, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_470 :
    m9t06u_00b_evBoxOk 2 ⟨3429, 3461, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_471 :
    m9t06u_00b_evBoxOk 2 ⟨3461, 3493, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_472 :
    m9t06u_00b_evBoxOk 2 ⟨3493, 3525, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_473 :
    m9t06u_00b_evBoxOk 2 ⟨3525, 3557, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_474 :
    m9t06u_00b_evBoxOk 2 ⟨3557, 3589, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_475 :
    m9t06u_00b_evBoxOk 2 ⟨3589, 3621, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_476 :
    m9t06u_00b_evBoxOk 2 ⟨3621, 3653, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_477 :
    m9t06u_00b_evBoxOk 2 ⟨3653, 3685, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_478 :
    m9t06u_00b_evBoxOk 2 ⟨3685, 3717, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_479 :
    m9t06u_00b_evBoxOk 2 ⟨3717, 3749, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_480 :
    m9t06u_00b_evBoxOk 2 ⟨3749, 3781, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_481 :
    m9t06u_00b_evBoxOk 2 ⟨3781, 3813, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_482 :
    m9t06u_00b_evBoxOk 2 ⟨3813, 3845, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_483 :
    m9t06u_00b_evBoxOk 2 ⟨3845, 3877, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_484 :
    m9t06u_00b_evBoxOk 2 ⟨3877, 3909, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_485 :
    m9t06u_00b_evBoxOk 2 ⟨3909, 3941, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_486 :
    m9t06u_00b_evBoxOk 2 ⟨3941, 3973, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_487 :
    m9t06u_00b_evBoxOk 2 ⟨3973, 4037, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_488 :
    m9t06u_00b_evBoxOk 2 ⟨4037, 4101, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_489 :
    m9t06u_00b_evBoxOk 2 ⟨4101, 4165, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_490 :
    m9t06u_00b_evBoxOk 2 ⟨4165, 4229, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_491 :
    m9t06u_00b_evBoxOk 2 ⟨4229, 4293, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_492 :
    m9t06u_00b_evBoxOk 2 ⟨4293, 4357, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_493 :
    m9t06u_00b_evBoxOk 2 ⟨4357, 4421, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_494 :
    m9t06u_00b_evBoxOk 2 ⟨4421, 4485, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_495 :
    m9t06u_00b_evBoxOk 2 ⟨4485, 4549, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_496 :
    m9t06u_00b_evBoxOk 2 ⟨4549, 4613, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_497 :
    m9t06u_00b_evBoxOk 2 ⟨4613, 4677, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_498 :
    m9t06u_00b_evBoxOk 2 ⟨4677, 4741, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_499 :
    m9t06u_00b_evBoxOk 2 ⟨4741, 4805, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_500 :
    m9t06u_00b_evBoxOk 2 ⟨4805, 4869, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_501 :
    m9t06u_00b_evBoxOk 2 ⟨4869, 4933, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_502 :
    m9t06u_00b_evBoxOk 2 ⟨4933, 4997, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_503 :
    m9t06u_00b_evBoxOk 2 ⟨4997, 5061, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_504 :
    m9t06u_00b_evBoxOk 2 ⟨5061, 5189, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_505 :
    m9t06u_00b_evBoxOk 2 ⟨5189, 5317, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_506 :
    m9t06u_00b_evBoxOk 2 ⟨5317, 5445, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_507 :
    m9t06u_00b_evBoxOk 2 ⟨5445, 5573, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_508 :
    m9t06u_00b_evBoxOk 2 ⟨5573, 5701, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_509 :
    m9t06u_00b_evBoxOk 2 ⟨5701, 5829, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_510 :
    m9t06u_00b_evBoxOk 2 ⟨5829, 5957, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_511 :
    m9t06u_00b_evBoxOk 2 ⟨5957, 6085, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_512 :
    m9t06u_00b_evBoxOk 2 ⟨6085, 6213, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_513 :
    m9t06u_00b_evBoxOk 2 ⟨6213, 6341, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_514 :
    m9t06u_00b_evBoxOk 2 ⟨6341, 6469, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_515 :
    m9t06u_00b_evBoxOk 2 ⟨6469, 6597, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_516 :
    m9t06u_00b_evBoxOk 2 ⟨6597, 6725, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_517 :
    m9t06u_00b_evBoxOk 2 ⟨6725, 6853, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_518 :
    m9t06u_00b_evBoxOk 2 ⟨6853, 6981, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_519 :
    m9t06u_00b_evBoxOk 2 ⟨6981, 7109, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_520 :
    m9t06u_00b_evBoxOk 2 ⟨7109, 7365, 256, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_521 :
    m9t06u_00b_evBoxOk 2 ⟨7365, 7621, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_522 :
    m9t06u_00b_evBoxOk 2 ⟨7621, 7877, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_523 :
    m9t06u_00b_evBoxOk 2 ⟨7877, 8133, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_524 :
    m9t06u_00b_evBoxOk 2 ⟨8133, 8389, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_525 :
    m9t06u_00b_evBoxOk 2 ⟨8389, 8645, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_526 :
    m9t06u_00b_evBoxOk 2 ⟨8645, 8901, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_527 :
    m9t06u_00b_evBoxOk 2 ⟨8901, 9157, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_528 :
    m9t06u_00b_evBoxOk 2 ⟨9157, 9413, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_529 :
    m9t06u_00b_evBoxOk 2 ⟨9413, 9669, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_530 :
    m9t06u_00b_evBoxOk 2 ⟨9669, 9925, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_531 :
    m9t06u_00b_evBoxOk 2 ⟨9925, 10181, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_532 :
    m9t06u_00b_evBoxOk 2 ⟨10181, 10437, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_533 :
    m9t06u_00b_evBoxOk 2 ⟨10437, 10693, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_534 :
    m9t06u_00b_evBoxOk 2 ⟨10693, 10949, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_535 :
    m9t06u_00b_evBoxOk 2 ⟨10949, 11205, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_536 :
    m9t06u_00b_evBoxOk 2 ⟨11205, 11717, 256, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_537 :
    m9t06u_00b_evBoxOk 2 ⟨23434, 24005, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_538 :
    m9t06u_00b_evBoxOk 2 ⟨24005, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_00b_ev2_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      532 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      3 1 (m9t06u_00b_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_59 <|
  hr
private theorem m9t06u_00b_ev2_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      1215 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      532 128 (m9t06u_00b_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_119 <|
  hr
private theorem m9t06u_00b_ev2_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      1401 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      1215 256 (m9t06u_00b_ev2_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_179 <|
  hr
private theorem m9t06u_00b_ev2_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      1553 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      1401 256 (m9t06u_00b_ev2_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_239 <|
  hr
private theorem m9t06u_00b_ev2_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      2097 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      1553 256 (m9t06u_00b_ev2_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_299 <|
  hr
private theorem m9t06u_00b_ev2_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      2465 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      2097 256 (m9t06u_00b_ev2_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_359 <|
  hr
private theorem m9t06u_00b_ev2_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      2709 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      2465 256 (m9t06u_00b_ev2_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_419 <|
  hr
private theorem m9t06u_00b_ev2_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      3749 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      2709 256 (m9t06u_00b_ev2_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_479 <|
  hr
private theorem m9t06u_00b_ev2_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      3749 256 m9t06u_00b_ev2_boxes_c8 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_497 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_498 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_499 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_500 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_501 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_502 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_503 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_504 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_505 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_506 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_507 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_508 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_509 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_510 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_511 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_512 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_513 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_514 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_515 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_516 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_517 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_518 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_519 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_520 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_521 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_522 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_523 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_524 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_525 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_526 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_527 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_528 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_529 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_530 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_531 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_532 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_533 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_534 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_535 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_536 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_537 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_00b_ev2_538 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t06u_00b_ev2_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_00b_m11 m9t06u_00b_m12 m9t06u_00b_m22
      m9t06u_00b_m11Col m9t06u_00b_m12Col m9t06u_00b_m22Col
      m9t06u_00b_hsI m9t06u_00b_hσI m9t06u_00b_heI
      2 48 1
      3 1 m9t06u_00b_ev2_boxes = true :=
  m9t06u_00b_ev2_ok_s0 <|
  m9t06u_00b_ev2_ok_s1 <|
  m9t06u_00b_ev2_ok_s2 <|
  m9t06u_00b_ev2_ok_s3 <|
  m9t06u_00b_ev2_ok_s4 <|
  m9t06u_00b_ev2_ok_s5 <|
  m9t06u_00b_ev2_ok_s6 <|
  m9t06u_00b_ev2_ok_s7 <|
  m9t06u_00b_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
