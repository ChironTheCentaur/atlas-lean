/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR03Core

/-!
# Mixed Odd Chunk 2 for `[0.5177,0.5184]x[1.37925,1.380667]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b5ar_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_03_od2_0 :
    b5ar_03_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_1 :
    b5ar_03_odBoxOk 2
      ⟨50, 51, 16, 45, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_2 :
    b5ar_03_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_3 :
    b5ar_03_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_4 :
    b5ar_03_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_5 :
    b5ar_03_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_6 :
    b5ar_03_odBoxOk 2
      ⟨110, 111, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_7 :
    b5ar_03_odBoxOk 2
      ⟨111, 112, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_8 :
    b5ar_03_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_9 :
    b5ar_03_odBoxOk 2
      ⟨113, 114, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_10 :
    b5ar_03_odBoxOk 2
      ⟨228, 229, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_11 :
    b5ar_03_odBoxOk 2
      ⟨229, 230, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_12 :
    b5ar_03_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_13 :
    b5ar_03_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_14 :
    b5ar_03_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_15 :
    b5ar_03_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_16 :
    b5ar_03_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_17 :
    b5ar_03_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_18 :
    b5ar_03_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_19 :
    b5ar_03_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_20 :
    b5ar_03_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_21 :
    b5ar_03_odBoxOk 2
      ⟨239, 240, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_22 :
    b5ar_03_odBoxOk 2
      ⟨240, 241, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_23 :
    b5ar_03_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_24 :
    b5ar_03_odBoxOk 2
      ⟨242, 243, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_25 :
    b5ar_03_odBoxOk 2
      ⟨243, 244, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_26 :
    b5ar_03_odBoxOk 2
      ⟨244, 245, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_27 :
    b5ar_03_odBoxOk 2
      ⟨245, 246, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_28 :
    b5ar_03_odBoxOk 2
      ⟨246, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_29 :
    b5ar_03_odBoxOk 2
      ⟨247, 248, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_30 :
    b5ar_03_odBoxOk 2
      ⟨248, 249, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_31 :
    b5ar_03_odBoxOk 2
      ⟨249, 250, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_32 :
    b5ar_03_odBoxOk 2
      ⟨250, 251, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_33 :
    b5ar_03_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_34 :
    b5ar_03_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_35 :
    b5ar_03_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_36 :
    b5ar_03_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_37 :
    b5ar_03_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_38 :
    b5ar_03_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_39 :
    b5ar_03_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_40 :
    b5ar_03_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_41 :
    b5ar_03_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_42 :
    b5ar_03_odBoxOk 2
      ⟨260, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_43 :
    b5ar_03_odBoxOk 2
      ⟨261, 262, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_44 :
    b5ar_03_odBoxOk 2
      ⟨262, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_45 :
    b5ar_03_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_46 :
    b5ar_03_odBoxOk 2
      ⟨264, 265, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_47 :
    b5ar_03_odBoxOk 2
      ⟨265, 266, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_48 :
    b5ar_03_odBoxOk 2
      ⟨266, 267, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_49 :
    b5ar_03_odBoxOk 2
      ⟨267, 268, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_50 :
    b5ar_03_odBoxOk 2
      ⟨268, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_51 :
    b5ar_03_odBoxOk 2
      ⟨269, 270, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_52 :
    b5ar_03_odBoxOk 2
      ⟨270, 271, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_53 :
    b5ar_03_odBoxOk 2
      ⟨271, 272, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_54 :
    b5ar_03_odBoxOk 2
      ⟨544, 545, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_55 :
    b5ar_03_odBoxOk 2
      ⟨545, 546, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_56 :
    b5ar_03_odBoxOk 2
      ⟨546, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_57 :
    b5ar_03_odBoxOk 2
      ⟨547, 548, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_58 :
    b5ar_03_odBoxOk 2
      ⟨548, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_59 :
    b5ar_03_odBoxOk 2
      ⟨549, 550, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_60 :
    b5ar_03_odBoxOk 2
      ⟨550, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_61 :
    b5ar_03_odBoxOk 2
      ⟨551, 552, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_62 :
    b5ar_03_odBoxOk 2
      ⟨552, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_63 :
    b5ar_03_odBoxOk 2
      ⟨553, 554, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_64 :
    b5ar_03_odBoxOk 2
      ⟨554, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_65 :
    b5ar_03_odBoxOk 2
      ⟨555, 556, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_66 :
    b5ar_03_odBoxOk 2
      ⟨556, 557, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_67 :
    b5ar_03_odBoxOk 2
      ⟨557, 558, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_68 :
    b5ar_03_odBoxOk 2
      ⟨558, 559, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_69 :
    b5ar_03_odBoxOk 2
      ⟨559, 560, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_70 :
    b5ar_03_odBoxOk 2
      ⟨560, 561, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_71 :
    b5ar_03_odBoxOk 2
      ⟨561, 562, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_72 :
    b5ar_03_odBoxOk 2
      ⟨562, 563, 128, 44, 17, 2, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_73 :
    b5ar_03_odBoxOk 2
      ⟨1126, 1127, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_74 :
    b5ar_03_odBoxOk 2
      ⟨1127, 1128, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_75 :
    b5ar_03_odBoxOk 2
      ⟨1128, 1129, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_76 :
    b5ar_03_odBoxOk 2
      ⟨1129, 1130, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_77 :
    b5ar_03_odBoxOk 2
      ⟨1130, 1131, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_78 :
    b5ar_03_odBoxOk 2
      ⟨1131, 1132, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_79 :
    b5ar_03_odBoxOk 2
      ⟨1132, 1133, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_80 :
    b5ar_03_odBoxOk 2
      ⟨1133, 1134, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_81 :
    b5ar_03_odBoxOk 2
      ⟨1134, 1135, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_82 :
    b5ar_03_odBoxOk 2
      ⟨1135, 1136, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_83 :
    b5ar_03_odBoxOk 2
      ⟨1136, 1137, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_84 :
    b5ar_03_odBoxOk 2
      ⟨1137, 1138, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_85 :
    b5ar_03_odBoxOk 2
      ⟨1138, 1139, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_86 :
    b5ar_03_odBoxOk 2
      ⟨1139, 1140, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_87 :
    b5ar_03_odBoxOk 2
      ⟨1140, 1141, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_88 :
    b5ar_03_odBoxOk 2
      ⟨1141, 1142, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_89 :
    b5ar_03_odBoxOk 2
      ⟨1142, 1143, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_90 :
    b5ar_03_odBoxOk 2
      ⟨1143, 1144, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_91 :
    b5ar_03_odBoxOk 2
      ⟨1144, 1145, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_92 :
    b5ar_03_odBoxOk 2
      ⟨1145, 1146, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_93 :
    b5ar_03_odBoxOk 2
      ⟨1146, 1147, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_94 :
    b5ar_03_odBoxOk 2
      ⟨1147, 1149, 256, 44, 19, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_95 :
    b5ar_03_odBoxOk 2
      ⟨1149, 1151, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_96 :
    b5ar_03_odBoxOk 2
      ⟨1151, 1153, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_97 :
    b5ar_03_odBoxOk 2
      ⟨1153, 1155, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_98 :
    b5ar_03_odBoxOk 2
      ⟨1155, 1157, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_99 :
    b5ar_03_odBoxOk 2
      ⟨1157, 1159, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_100 :
    b5ar_03_odBoxOk 2
      ⟨1159, 1161, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_101 :
    b5ar_03_odBoxOk 2
      ⟨1161, 1163, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_102 :
    b5ar_03_odBoxOk 2
      ⟨1163, 1165, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_103 :
    b5ar_03_odBoxOk 2
      ⟨1165, 1167, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_104 :
    b5ar_03_odBoxOk 2
      ⟨1167, 1169, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_105 :
    b5ar_03_odBoxOk 2
      ⟨1169, 1171, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_106 :
    b5ar_03_odBoxOk 2
      ⟨1171, 1173, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_107 :
    b5ar_03_odBoxOk 2
      ⟨1173, 1175, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_108 :
    b5ar_03_odBoxOk 2
      ⟨1175, 1177, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_109 :
    b5ar_03_odBoxOk 2
      ⟨1177, 1181, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_110 :
    b5ar_03_odBoxOk 2
      ⟨1181, 1185, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_111 :
    b5ar_03_odBoxOk 2
      ⟨1185, 1189, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_112 :
    b5ar_03_odBoxOk 2
      ⟨1189, 1193, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_113 :
    b5ar_03_odBoxOk 2
      ⟨1193, 1197, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_114 :
    b5ar_03_odBoxOk 2
      ⟨1197, 1201, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_115 :
    b5ar_03_odBoxOk 2
      ⟨1201, 1205, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_116 :
    b5ar_03_odBoxOk 2
      ⟨1205, 1209, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_117 :
    b5ar_03_odBoxOk 2
      ⟨1209, 1213, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_118 :
    b5ar_03_odBoxOk 2
      ⟨1213, 1217, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_119 :
    b5ar_03_odBoxOk 2
      ⟨1217, 1221, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_120 :
    b5ar_03_odBoxOk 2
      ⟨1221, 1225, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_121 :
    b5ar_03_odBoxOk 2
      ⟨1225, 1229, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_122 :
    b5ar_03_odBoxOk 2
      ⟨1229, 1233, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_123 :
    b5ar_03_odBoxOk 2
      ⟨1233, 1237, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_124 :
    b5ar_03_odBoxOk 2
      ⟨1237, 1241, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_125 :
    b5ar_03_odBoxOk 2
      ⟨1241, 1245, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_126 :
    b5ar_03_odBoxOk 2
      ⟨1245, 1249, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_127 :
    b5ar_03_odBoxOk 2
      ⟨1249, 1253, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_128 :
    b5ar_03_odBoxOk 2
      ⟨1253, 1257, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_129 :
    b5ar_03_odBoxOk 2
      ⟨1257, 1265, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_130 :
    b5ar_03_odBoxOk 2
      ⟨1265, 1273, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_131 :
    b5ar_03_odBoxOk 2
      ⟨1273, 1281, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_132 :
    b5ar_03_odBoxOk 2
      ⟨1281, 1289, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_133 :
    b5ar_03_odBoxOk 2
      ⟨1289, 1297, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_134 :
    b5ar_03_odBoxOk 2
      ⟨1297, 1305, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_135 :
    b5ar_03_odBoxOk 2
      ⟨1305, 1313, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_136 :
    b5ar_03_odBoxOk 2
      ⟨1313, 1321, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_137 :
    b5ar_03_odBoxOk 2
      ⟨1321, 1329, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_138 :
    b5ar_03_odBoxOk 2
      ⟨1329, 1337, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_139 :
    b5ar_03_odBoxOk 2
      ⟨1337, 1345, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_140 :
    b5ar_03_odBoxOk 2
      ⟨1345, 1353, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_141 :
    b5ar_03_odBoxOk 2
      ⟨1353, 1361, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_142 :
    b5ar_03_odBoxOk 2
      ⟨1361, 1369, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_143 :
    b5ar_03_odBoxOk 2
      ⟨1369, 1377, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_144 :
    b5ar_03_odBoxOk 2
      ⟨1377, 1385, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_145 :
    b5ar_03_odBoxOk 2
      ⟨1385, 1393, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_146 :
    b5ar_03_odBoxOk 2
      ⟨1393, 1401, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_147 :
    b5ar_03_odBoxOk 2
      ⟨1401, 1409, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_148 :
    b5ar_03_odBoxOk 2
      ⟨1409, 1417, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_149 :
    b5ar_03_odBoxOk 2
      ⟨1417, 1425, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_150 :
    b5ar_03_odBoxOk 2
      ⟨1425, 1433, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_151 :
    b5ar_03_odBoxOk 2
      ⟨1433, 1441, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_152 :
    b5ar_03_odBoxOk 2
      ⟨1441, 1449, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_153 :
    b5ar_03_odBoxOk 2
      ⟨1449, 1457, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_154 :
    b5ar_03_odBoxOk 2
      ⟨1457, 1465, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_155 :
    b5ar_03_odBoxOk 2
      ⟨1465, 1473, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_156 :
    b5ar_03_odBoxOk 2
      ⟨1473, 1481, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_157 :
    b5ar_03_odBoxOk 2
      ⟨1481, 1489, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_158 :
    b5ar_03_odBoxOk 2
      ⟨1489, 1497, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_159 :
    b5ar_03_odBoxOk 2
      ⟨1497, 1505, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_160 :
    b5ar_03_odBoxOk 2
      ⟨1505, 1513, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_161 :
    b5ar_03_odBoxOk 2
      ⟨1513, 1521, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_162 :
    b5ar_03_odBoxOk 2
      ⟨1521, 1529, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_163 :
    b5ar_03_odBoxOk 2
      ⟨1529, 1537, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_164 :
    b5ar_03_odBoxOk 2
      ⟨1537, 1545, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_165 :
    b5ar_03_odBoxOk 2
      ⟨1545, 1553, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_166 :
    b5ar_03_odBoxOk 2
      ⟨1553, 1561, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_167 :
    b5ar_03_odBoxOk 2
      ⟨1561, 1569, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_168 :
    b5ar_03_odBoxOk 2
      ⟨1569, 1577, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_169 :
    b5ar_03_odBoxOk 2
      ⟨1577, 1585, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_170 :
    b5ar_03_odBoxOk 2
      ⟨1585, 1593, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_171 :
    b5ar_03_odBoxOk 2
      ⟨1593, 1601, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_172 :
    b5ar_03_odBoxOk 2
      ⟨1601, 1609, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_173 :
    b5ar_03_odBoxOk 2
      ⟨1609, 1617, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_174 :
    b5ar_03_odBoxOk 2
      ⟨1617, 1625, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_175 :
    b5ar_03_odBoxOk 2
      ⟨1625, 1633, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_176 :
    b5ar_03_odBoxOk 2
      ⟨1633, 1641, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_177 :
    b5ar_03_odBoxOk 2
      ⟨1641, 1649, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_178 :
    b5ar_03_odBoxOk 2
      ⟨1649, 1657, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_179 :
    b5ar_03_odBoxOk 2
      ⟨1657, 1665, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_180 :
    b5ar_03_odBoxOk 2
      ⟨1665, 1673, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_181 :
    b5ar_03_odBoxOk 2
      ⟨1673, 1681, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_182 :
    b5ar_03_odBoxOk 2
      ⟨1681, 1689, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_183 :
    b5ar_03_odBoxOk 2
      ⟨1689, 1697, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_184 :
    b5ar_03_odBoxOk 2
      ⟨1697, 1705, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_185 :
    b5ar_03_odBoxOk 2
      ⟨1705, 1713, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_186 :
    b5ar_03_odBoxOk 2
      ⟨1713, 1721, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_187 :
    b5ar_03_odBoxOk 2
      ⟨1721, 1729, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_188 :
    b5ar_03_odBoxOk 2
      ⟨1729, 1737, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_189 :
    b5ar_03_odBoxOk 2
      ⟨1737, 1745, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_190 :
    b5ar_03_odBoxOk 2
      ⟨1745, 1753, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_191 :
    b5ar_03_odBoxOk 2
      ⟨1753, 1761, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_192 :
    b5ar_03_odBoxOk 2
      ⟨1761, 1769, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_193 :
    b5ar_03_odBoxOk 2
      ⟨1769, 1777, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_194 :
    b5ar_03_odBoxOk 2
      ⟨1777, 1785, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_195 :
    b5ar_03_odBoxOk 2
      ⟨1785, 1793, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_196 :
    b5ar_03_odBoxOk 2
      ⟨1793, 1801, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_197 :
    b5ar_03_odBoxOk 2
      ⟨1801, 1809, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_198 :
    b5ar_03_odBoxOk 2
      ⟨1809, 1817, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_199 :
    b5ar_03_odBoxOk 2
      ⟨1817, 1825, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_200 :
    b5ar_03_odBoxOk 2
      ⟨1825, 1833, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_201 :
    b5ar_03_odBoxOk 2
      ⟨1833, 1841, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_202 :
    b5ar_03_odBoxOk 2
      ⟨1841, 1849, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_203 :
    b5ar_03_odBoxOk 2
      ⟨1849, 1857, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_204 :
    b5ar_03_odBoxOk 2
      ⟨1857, 1865, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_205 :
    b5ar_03_odBoxOk 2
      ⟨1865, 1873, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_206 :
    b5ar_03_odBoxOk 2
      ⟨1873, 1881, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_207 :
    b5ar_03_odBoxOk 2
      ⟨1881, 1897, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_208 :
    b5ar_03_odBoxOk 2
      ⟨1897, 1913, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_209 :
    b5ar_03_odBoxOk 2
      ⟨1913, 1929, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_210 :
    b5ar_03_odBoxOk 2
      ⟨1929, 1945, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_211 :
    b5ar_03_odBoxOk 2
      ⟨1945, 1961, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_212 :
    b5ar_03_odBoxOk 2
      ⟨1961, 1977, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_213 :
    b5ar_03_odBoxOk 2
      ⟨1977, 1993, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_214 :
    b5ar_03_odBoxOk 2
      ⟨1993, 2009, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_215 :
    b5ar_03_odBoxOk 2
      ⟨2009, 2025, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_216 :
    b5ar_03_odBoxOk 2
      ⟨2025, 2041, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_217 :
    b5ar_03_odBoxOk 2
      ⟨2041, 2057, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_218 :
    b5ar_03_odBoxOk 2
      ⟨2057, 2073, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_219 :
    b5ar_03_odBoxOk 2
      ⟨2073, 2089, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_220 :
    b5ar_03_odBoxOk 2
      ⟨2089, 2105, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_221 :
    b5ar_03_odBoxOk 2
      ⟨2105, 2121, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_222 :
    b5ar_03_odBoxOk 2
      ⟨2121, 2137, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_223 :
    b5ar_03_odBoxOk 2
      ⟨2137, 2153, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_224 :
    b5ar_03_odBoxOk 2
      ⟨2153, 2169, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_225 :
    b5ar_03_odBoxOk 2
      ⟨2169, 2185, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_226 :
    b5ar_03_odBoxOk 2
      ⟨2185, 2201, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_227 :
    b5ar_03_odBoxOk 2
      ⟨2201, 2233, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_228 :
    b5ar_03_odBoxOk 2
      ⟨2233, 2265, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_229 :
    b5ar_03_odBoxOk 2
      ⟨2265, 2297, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_230 :
    b5ar_03_odBoxOk 2
      ⟨2297, 2329, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_231 :
    b5ar_03_odBoxOk 2
      ⟨2329, 2361, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_232 :
    b5ar_03_odBoxOk 2
      ⟨2361, 2393, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_233 :
    b5ar_03_odBoxOk 2
      ⟨2393, 2425, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_234 :
    b5ar_03_odBoxOk 2
      ⟨2425, 2457, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_235 :
    b5ar_03_odBoxOk 2
      ⟨2457, 2489, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_236 :
    b5ar_03_odBoxOk 2
      ⟨2489, 2521, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_237 :
    b5ar_03_odBoxOk 2
      ⟨2521, 2553, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_238 :
    b5ar_03_odBoxOk 2
      ⟨2553, 2585, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_239 :
    b5ar_03_odBoxOk 2
      ⟨2585, 2617, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_240 :
    b5ar_03_odBoxOk 2
      ⟨2617, 2649, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_241 :
    b5ar_03_odBoxOk 2
      ⟨2649, 2681, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_242 :
    b5ar_03_odBoxOk 2
      ⟨2681, 2713, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_243 :
    b5ar_03_odBoxOk 2
      ⟨2713, 2745, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_244 :
    b5ar_03_odBoxOk 2
      ⟨2745, 2777, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_245 :
    b5ar_03_odBoxOk 2
      ⟨2777, 2809, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_246 :
    b5ar_03_odBoxOk 2
      ⟨2809, 2873, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_247 :
    b5ar_03_odBoxOk 2
      ⟨2873, 2937, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_248 :
    b5ar_03_odBoxOk 2
      ⟨2937, 3001, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_249 :
    b5ar_03_odBoxOk 2
      ⟨3001, 3065, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_250 :
    b5ar_03_odBoxOk 2
      ⟨3065, 3129, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_251 :
    b5ar_03_odBoxOk 2
      ⟨3129, 3193, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_252 :
    b5ar_03_odBoxOk 2
      ⟨3193, 3257, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_253 :
    b5ar_03_odBoxOk 2
      ⟨3257, 3321, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_254 :
    b5ar_03_odBoxOk 2
      ⟨3321, 3385, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_255 :
    b5ar_03_odBoxOk 2
      ⟨3385, 3449, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_256 :
    b5ar_03_odBoxOk 2
      ⟨3449, 3513, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_257 :
    b5ar_03_odBoxOk 2
      ⟨3513, 3577, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_258 :
    b5ar_03_odBoxOk 2
      ⟨3577, 3641, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_259 :
    b5ar_03_odBoxOk 2
      ⟨3641, 3705, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_260 :
    b5ar_03_odBoxOk 2
      ⟨3705, 3769, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_261 :
    b5ar_03_odBoxOk 2
      ⟨3769, 3833, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_262 :
    b5ar_03_odBoxOk 2
      ⟨3833, 3897, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_263 :
    b5ar_03_odBoxOk 2
      ⟨3897, 3961, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_264 :
    b5ar_03_odBoxOk 2
      ⟨3961, 4025, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_265 :
    b5ar_03_odBoxOk 2
      ⟨4025, 4153, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_266 :
    b5ar_03_odBoxOk 2
      ⟨4153, 4281, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_267 :
    b5ar_03_odBoxOk 2
      ⟨4281, 4409, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_268 :
    b5ar_03_odBoxOk 2
      ⟨4409, 4537, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_269 :
    b5ar_03_odBoxOk 2
      ⟨4537, 4665, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_270 :
    b5ar_03_odBoxOk 2
      ⟨4665, 4793, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_271 :
    b5ar_03_odBoxOk 2
      ⟨4793, 4921, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_272 :
    b5ar_03_odBoxOk 2
      ⟨4921, 5049, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_273 :
    b5ar_03_odBoxOk 2
      ⟨5049, 5177, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_274 :
    b5ar_03_odBoxOk 2
      ⟨5177, 5305, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_275 :
    b5ar_03_odBoxOk 2
      ⟨5305, 5433, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_276 :
    b5ar_03_odBoxOk 2
      ⟨5433, 5561, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_277 :
    b5ar_03_odBoxOk 2
      ⟨5561, 5689, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_278 :
    b5ar_03_odBoxOk 2
      ⟨5689, 5817, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_279 :
    b5ar_03_odBoxOk 2
      ⟨5817, 5945, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_280 :
    b5ar_03_odBoxOk 2
      ⟨5945, 6073, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_281 :
    b5ar_03_odBoxOk 2
      ⟨6073, 6201, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_282 :
    b5ar_03_odBoxOk 2
      ⟨6201, 6329, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_283 :
    b5ar_03_odBoxOk 2
      ⟨6329, 6585, 256, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_284 :
    b5ar_03_odBoxOk 2
      ⟨6585, 6841, 256, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_285 :
    b5ar_03_odBoxOk 2
      ⟨6841, 7097, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_286 :
    b5ar_03_odBoxOk 2
      ⟨7097, 7353, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_287 :
    b5ar_03_odBoxOk 2
      ⟨7353, 7609, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_288 :
    b5ar_03_odBoxOk 2
      ⟨7609, 7865, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_289 :
    b5ar_03_odBoxOk 2
      ⟨7865, 8121, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_290 :
    b5ar_03_odBoxOk 2
      ⟨8121, 8377, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_291 :
    b5ar_03_odBoxOk 2
      ⟨8377, 8633, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_292 :
    b5ar_03_odBoxOk 2
      ⟨8633, 8889, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_293 :
    b5ar_03_odBoxOk 2
      ⟨8889, 9145, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_294 :
    b5ar_03_odBoxOk 2
      ⟨9145, 9401, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_295 :
    b5ar_03_odBoxOk 2
      ⟨9401, 9657, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_296 :
    b5ar_03_odBoxOk 2
      ⟨9657, 9913, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_297 :
    b5ar_03_odBoxOk 2
      ⟨9913, 10169, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_298 :
    b5ar_03_odBoxOk 2
      ⟨10169, 10425, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_299 :
    b5ar_03_odBoxOk 2
      ⟨10425, 10681, 256, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_300 :
    b5ar_03_odBoxOk 2
      ⟨10681, 11193, 256, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_301 :
    b5ar_03_odBoxOk 2
      ⟨11193, 11705, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_302 :
    b5ar_03_odBoxOk 2
      ⟨23410, 23993, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_303 :
    b5ar_03_odBoxOk 2
      ⟨23993, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_03_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 2
      48 1
      550 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 2
      48 1
      3 1 (b5ar_03_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_59 <|
  hr
private theorem b5ar_03_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 2
      48 1
      1221 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 2
      48 1
      550 128 (b5ar_03_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_119 <|
  hr
private theorem b5ar_03_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 2
      48 1
      1665 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 2
      48 1
      1221 256 (b5ar_03_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_179 <|
  hr
private theorem b5ar_03_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 2
      48 1
      2617 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 2
      48 1
      1665 256 (b5ar_03_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_239 <|
  hr
private theorem b5ar_03_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 2
      48 1
      10681 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 2
      48 1
      2617 256 (b5ar_03_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_299 <|
  hr
private theorem b5ar_03_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 2
      48 1
      10681 256 b5ar_03_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_03_od2_303 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5ar_03_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_03_pPos b5ar_03_pNeg b5ar_03_pPosCol b5ar_03_pNegCol
      31062 31104 82755 82840 60000 2
      48 1
      3 1 b5ar_03_od2_boxes = true :=
  b5ar_03_od2_ok_s0 <|
  b5ar_03_od2_ok_s1 <|
  b5ar_03_od2_ok_s2 <|
  b5ar_03_od2_ok_s3 <|
  b5ar_03_od2_ok_s4 <|
  b5ar_03_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
