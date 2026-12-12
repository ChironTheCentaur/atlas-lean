/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0206Core

/-!
# Mixed Odd Chunk 3 for `[0.516,0.517]x[1.387,1.3875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t02_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_06_od3_0 :
    m9t02_06_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_1 :
    m9t02_06_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_2 :
    m9t02_06_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_3 :
    m9t02_06_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_4 :
    m9t02_06_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_5 :
    m9t02_06_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_6 :
    m9t02_06_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_7 :
    m9t02_06_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_8 :
    m9t02_06_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_9 :
    m9t02_06_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_10 :
    m9t02_06_odBoxOk 3
      ⟨275, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_11 :
    m9t02_06_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_12 :
    m9t02_06_odBoxOk 3
      ⟨279, 281, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_13 :
    m9t02_06_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_14 :
    m9t02_06_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_15 :
    m9t02_06_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_16 :
    m9t02_06_odBoxOk 3
      ⟨284, 285, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_17 :
    m9t02_06_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_18 :
    m9t02_06_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_19 :
    m9t02_06_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_20 :
    m9t02_06_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_21 :
    m9t02_06_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_22 :
    m9t02_06_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_23 :
    m9t02_06_odBoxOk 3
      ⟨579, 580, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_24 :
    m9t02_06_odBoxOk 3
      ⟨580, 581, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_25 :
    m9t02_06_odBoxOk 3
      ⟨581, 582, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_26 :
    m9t02_06_odBoxOk 3
      ⟨582, 583, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_27 :
    m9t02_06_odBoxOk 3
      ⟨1166, 1167, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_28 :
    m9t02_06_odBoxOk 3
      ⟨1167, 1168, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_29 :
    m9t02_06_odBoxOk 3
      ⟨1168, 1169, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_30 :
    m9t02_06_odBoxOk 3
      ⟨1169, 1170, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_31 :
    m9t02_06_odBoxOk 3
      ⟨1170, 1171, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_32 :
    m9t02_06_odBoxOk 3
      ⟨1171, 1172, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_33 :
    m9t02_06_odBoxOk 3
      ⟨1172, 1173, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_34 :
    m9t02_06_odBoxOk 3
      ⟨1173, 1174, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_35 :
    m9t02_06_odBoxOk 3
      ⟨1174, 1175, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_36 :
    m9t02_06_odBoxOk 3
      ⟨1175, 1176, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_37 :
    m9t02_06_odBoxOk 3
      ⟨1176, 1177, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_38 :
    m9t02_06_odBoxOk 3
      ⟨1177, 1178, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_39 :
    m9t02_06_odBoxOk 3
      ⟨1178, 1179, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_40 :
    m9t02_06_odBoxOk 3
      ⟨1179, 1180, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_41 :
    m9t02_06_odBoxOk 3
      ⟨1180, 1181, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_42 :
    m9t02_06_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_43 :
    m9t02_06_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_44 :
    m9t02_06_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_45 :
    m9t02_06_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_46 :
    m9t02_06_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_47 :
    m9t02_06_odBoxOk 3
      ⟨1186, 1187, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_48 :
    m9t02_06_odBoxOk 3
      ⟨1187, 1188, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_49 :
    m9t02_06_odBoxOk 3
      ⟨1188, 1189, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_50 :
    m9t02_06_odBoxOk 3
      ⟨1189, 1190, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_51 :
    m9t02_06_odBoxOk 3
      ⟨1190, 1191, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_52 :
    m9t02_06_odBoxOk 3
      ⟨1191, 1192, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_53 :
    m9t02_06_odBoxOk 3
      ⟨596, 597, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_54 :
    m9t02_06_odBoxOk 3
      ⟨597, 598, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_55 :
    m9t02_06_odBoxOk 3
      ⟨598, 599, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_56 :
    m9t02_06_odBoxOk 3
      ⟨599, 600, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_57 :
    m9t02_06_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_58 :
    m9t02_06_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_59 :
    m9t02_06_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_60 :
    m9t02_06_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_61 :
    m9t02_06_odBoxOk 3
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_62 :
    m9t02_06_odBoxOk 3
      ⟨605, 606, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_63 :
    m9t02_06_odBoxOk 3
      ⟨606, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_64 :
    m9t02_06_odBoxOk 3
      ⟨607, 608, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_65 :
    m9t02_06_odBoxOk 3
      ⟨608, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_66 :
    m9t02_06_odBoxOk 3
      ⟨609, 610, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_67 :
    m9t02_06_odBoxOk 3
      ⟨305, 306, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_68 :
    m9t02_06_odBoxOk 3
      ⟨306, 307, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_69 :
    m9t02_06_odBoxOk 3
      ⟨307, 308, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_70 :
    m9t02_06_odBoxOk 3
      ⟨308, 309, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_71 :
    m9t02_06_odBoxOk 3
      ⟨309, 310, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_72 :
    m9t02_06_odBoxOk 3
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_73 :
    m9t02_06_odBoxOk 3
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_74 :
    m9t02_06_odBoxOk 3
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_75 :
    m9t02_06_odBoxOk 3
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_76 :
    m9t02_06_odBoxOk 3
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_77 :
    m9t02_06_odBoxOk 3
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_78 :
    m9t02_06_odBoxOk 3
      ⟨316, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_79 :
    m9t02_06_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_80 :
    m9t02_06_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_81 :
    m9t02_06_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_82 :
    m9t02_06_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_83 :
    m9t02_06_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_84 :
    m9t02_06_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_85 :
    m9t02_06_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_86 :
    m9t02_06_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_87 :
    m9t02_06_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_88 :
    m9t02_06_odBoxOk 3
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_89 :
    m9t02_06_odBoxOk 3
      ⟨327, 328, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_90 :
    m9t02_06_odBoxOk 3
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_91 :
    m9t02_06_odBoxOk 3
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_92 :
    m9t02_06_odBoxOk 3
      ⟨330, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_93 :
    m9t02_06_odBoxOk 3
      ⟨331, 332, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_94 :
    m9t02_06_odBoxOk 3
      ⟨332, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_95 :
    m9t02_06_odBoxOk 3
      ⟨333, 334, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_96 :
    m9t02_06_odBoxOk 3
      ⟨334, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_97 :
    m9t02_06_odBoxOk 3
      ⟨335, 336, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_98 :
    m9t02_06_odBoxOk 3
      ⟨336, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_99 :
    m9t02_06_odBoxOk 3
      ⟨337, 338, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_100 :
    m9t02_06_odBoxOk 3
      ⟨338, 339, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_101 :
    m9t02_06_odBoxOk 3
      ⟨339, 340, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_102 :
    m9t02_06_odBoxOk 3
      ⟨340, 341, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_103 :
    m9t02_06_odBoxOk 3
      ⟨341, 342, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_104 :
    m9t02_06_odBoxOk 3
      ⟨342, 343, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_105 :
    m9t02_06_odBoxOk 3
      ⟨343, 344, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_106 :
    m9t02_06_odBoxOk 3
      ⟨344, 345, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_107 :
    m9t02_06_odBoxOk 3
      ⟨345, 346, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_108 :
    m9t02_06_odBoxOk 3
      ⟨346, 347, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_109 :
    m9t02_06_odBoxOk 3
      ⟨347, 348, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_110 :
    m9t02_06_odBoxOk 3
      ⟨348, 349, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_111 :
    m9t02_06_odBoxOk 3
      ⟨349, 350, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_112 :
    m9t02_06_odBoxOk 3
      ⟨350, 351, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_113 :
    m9t02_06_odBoxOk 3
      ⟨351, 352, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_114 :
    m9t02_06_odBoxOk 3
      ⟨352, 353, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_115 :
    m9t02_06_odBoxOk 3
      ⟨353, 354, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_116 :
    m9t02_06_odBoxOk 3
      ⟨354, 355, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_117 :
    m9t02_06_odBoxOk 3
      ⟨355, 356, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_118 :
    m9t02_06_odBoxOk 3
      ⟨356, 357, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_119 :
    m9t02_06_odBoxOk 3
      ⟨357, 358, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_120 :
    m9t02_06_odBoxOk 3
      ⟨358, 359, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_121 :
    m9t02_06_odBoxOk 3
      ⟨359, 360, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_122 :
    m9t02_06_odBoxOk 3
      ⟨360, 361, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_123 :
    m9t02_06_odBoxOk 3
      ⟨361, 362, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_124 :
    m9t02_06_odBoxOk 3
      ⟨362, 363, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_125 :
    m9t02_06_odBoxOk 3
      ⟨363, 364, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_126 :
    m9t02_06_odBoxOk 3
      ⟨364, 365, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_127 :
    m9t02_06_odBoxOk 3
      ⟨365, 366, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_128 :
    m9t02_06_odBoxOk 3
      ⟨366, 367, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_129 :
    m9t02_06_odBoxOk 3
      ⟨367, 369, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_130 :
    m9t02_06_odBoxOk 3
      ⟨369, 371, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_131 :
    m9t02_06_odBoxOk 3
      ⟨371, 373, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_132 :
    m9t02_06_odBoxOk 3
      ⟨373, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_133 :
    m9t02_06_odBoxOk 3
      ⟨375, 377, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_134 :
    m9t02_06_odBoxOk 3
      ⟨377, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_135 :
    m9t02_06_odBoxOk 3
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_136 :
    m9t02_06_odBoxOk 3
      ⟨381, 383, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_137 :
    m9t02_06_odBoxOk 3
      ⟨383, 385, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_138 :
    m9t02_06_odBoxOk 3
      ⟨385, 387, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_139 :
    m9t02_06_odBoxOk 3
      ⟨387, 389, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_140 :
    m9t02_06_odBoxOk 3
      ⟨389, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_141 :
    m9t02_06_odBoxOk 3
      ⟨393, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_142 :
    m9t02_06_odBoxOk 3
      ⟨397, 401, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_143 :
    m9t02_06_odBoxOk 3
      ⟨401, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_144 :
    m9t02_06_odBoxOk 3
      ⟨405, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_145 :
    m9t02_06_odBoxOk 3
      ⟨409, 413, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_146 :
    m9t02_06_odBoxOk 3
      ⟨413, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_147 :
    m9t02_06_odBoxOk 3
      ⟨417, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_148 :
    m9t02_06_odBoxOk 3
      ⟨421, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_149 :
    m9t02_06_odBoxOk 3
      ⟨425, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_150 :
    m9t02_06_odBoxOk 3
      ⟨429, 433, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_151 :
    m9t02_06_odBoxOk 3
      ⟨433, 437, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_152 :
    m9t02_06_odBoxOk 3
      ⟨437, 445, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_153 :
    m9t02_06_odBoxOk 3
      ⟨445, 453, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_154 :
    m9t02_06_odBoxOk 3
      ⟨453, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_155 :
    m9t02_06_odBoxOk 3
      ⟨461, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_156 :
    m9t02_06_odBoxOk 3
      ⟨469, 477, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_157 :
    m9t02_06_odBoxOk 3
      ⟨477, 485, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_158 :
    m9t02_06_odBoxOk 3
      ⟨485, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_159 :
    m9t02_06_odBoxOk 3
      ⟨493, 501, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_160 :
    m9t02_06_odBoxOk 3
      ⟨501, 509, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_161 :
    m9t02_06_odBoxOk 3
      ⟨509, 517, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_162 :
    m9t02_06_odBoxOk 3
      ⟨517, 525, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_163 :
    m9t02_06_odBoxOk 3
      ⟨525, 533, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_164 :
    m9t02_06_odBoxOk 3
      ⟨533, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_165 :
    m9t02_06_odBoxOk 3
      ⟨541, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_166 :
    m9t02_06_odBoxOk 3
      ⟨549, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_167 :
    m9t02_06_odBoxOk 3
      ⟨557, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_168 :
    m9t02_06_odBoxOk 3
      ⟨565, 573, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_169 :
    m9t02_06_odBoxOk 3
      ⟨573, 589, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_170 :
    m9t02_06_odBoxOk 3
      ⟨589, 605, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_171 :
    m9t02_06_odBoxOk 3
      ⟨605, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_172 :
    m9t02_06_odBoxOk 3
      ⟨621, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_173 :
    m9t02_06_odBoxOk 3
      ⟨637, 653, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_174 :
    m9t02_06_odBoxOk 3
      ⟨653, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_175 :
    m9t02_06_odBoxOk 3
      ⟨669, 685, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_176 :
    m9t02_06_odBoxOk 3
      ⟨685, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_177 :
    m9t02_06_odBoxOk 3
      ⟨701, 717, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_178 :
    m9t02_06_odBoxOk 3
      ⟨717, 733, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_179 :
    m9t02_06_odBoxOk 3
      ⟨733, 749, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_180 :
    m9t02_06_odBoxOk 3
      ⟨749, 765, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_181 :
    m9t02_06_odBoxOk 3
      ⟨765, 781, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_182 :
    m9t02_06_odBoxOk 3
      ⟨781, 797, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_183 :
    m9t02_06_odBoxOk 3
      ⟨797, 813, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_184 :
    m9t02_06_odBoxOk 3
      ⟨813, 829, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_185 :
    m9t02_06_odBoxOk 3
      ⟨829, 845, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_186 :
    m9t02_06_odBoxOk 3
      ⟨845, 861, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_187 :
    m9t02_06_odBoxOk 3
      ⟨861, 877, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_188 :
    m9t02_06_odBoxOk 3
      ⟨877, 893, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_189 :
    m9t02_06_odBoxOk 3
      ⟨893, 909, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_190 :
    m9t02_06_odBoxOk 3
      ⟨909, 925, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_191 :
    m9t02_06_odBoxOk 3
      ⟨925, 957, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_192 :
    m9t02_06_odBoxOk 3
      ⟨957, 989, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_193 :
    m9t02_06_odBoxOk 3
      ⟨989, 1021, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_194 :
    m9t02_06_odBoxOk 3
      ⟨1021, 1053, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_195 :
    m9t02_06_odBoxOk 3
      ⟨1053, 1085, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_196 :
    m9t02_06_odBoxOk 3
      ⟨1085, 1117, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_197 :
    m9t02_06_odBoxOk 3
      ⟨1117, 1149, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_198 :
    m9t02_06_odBoxOk 3
      ⟨1149, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_199 :
    m9t02_06_odBoxOk 3
      ⟨1181, 1213, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_200 :
    m9t02_06_odBoxOk 3
      ⟨1213, 1245, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_201 :
    m9t02_06_odBoxOk 3
      ⟨1245, 1277, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_202 :
    m9t02_06_odBoxOk 3
      ⟨1277, 1309, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_203 :
    m9t02_06_odBoxOk 3
      ⟨1309, 1341, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_204 :
    m9t02_06_odBoxOk 3
      ⟨1341, 1373, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_205 :
    m9t02_06_odBoxOk 3
      ⟨1373, 1437, 64, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_206 :
    m9t02_06_odBoxOk 3
      ⟨1437, 1501, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_207 :
    m9t02_06_odBoxOk 3
      ⟨1501, 1565, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_208 :
    m9t02_06_odBoxOk 3
      ⟨1565, 1629, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_209 :
    m9t02_06_odBoxOk 3
      ⟨1629, 1693, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_210 :
    m9t02_06_odBoxOk 3
      ⟨1693, 1757, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_211 :
    m9t02_06_odBoxOk 3
      ⟨1757, 1821, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_212 :
    m9t02_06_odBoxOk 3
      ⟨1821, 1885, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_213 :
    m9t02_06_odBoxOk 3
      ⟨1885, 1949, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_214 :
    m9t02_06_odBoxOk 3
      ⟨1949, 2013, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_215 :
    m9t02_06_odBoxOk 3
      ⟨2013, 2077, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_216 :
    m9t02_06_odBoxOk 3
      ⟨2077, 2141, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_217 :
    m9t02_06_odBoxOk 3
      ⟨2141, 2269, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_218 :
    m9t02_06_odBoxOk 3
      ⟨2269, 2397, 64, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_219 :
    m9t02_06_odBoxOk 3
      ⟨2397, 2525, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_220 :
    m9t02_06_odBoxOk 3
      ⟨2525, 2653, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_221 :
    m9t02_06_odBoxOk 3
      ⟨2653, 2781, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_222 :
    m9t02_06_odBoxOk 3
      ⟨2781, 2909, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_223 :
    m9t02_06_odBoxOk 3
      ⟨2909, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_06_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_06_pPos m9t02_06_pNeg m9t02_06_pPosCol m9t02_06_pNegCol
      1032 1034 2774 2775 2000 3
      48 1
      603 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_06_pPos m9t02_06_pNeg m9t02_06_pPosCol m9t02_06_pNegCol
      1032 1034 2774 2775 2000 3
      48 1
      4 1 (m9t02_06_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_59 <|
  hr
private theorem m9t02_06_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_06_pPos m9t02_06_pNeg m9t02_06_pPosCol m9t02_06_pNegCol
      1032 1034 2774 2775 2000 3
      48 1
      358 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_06_pPos m9t02_06_pNeg m9t02_06_pPosCol m9t02_06_pNegCol
      1032 1034 2774 2775 2000 3
      48 1
      603 128 (m9t02_06_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_119 <|
  hr
private theorem m9t02_06_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_06_pPos m9t02_06_pNeg m9t02_06_pPosCol m9t02_06_pNegCol
      1032 1034 2774 2775 2000 3
      48 1
      749 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_06_pPos m9t02_06_pNeg m9t02_06_pPosCol m9t02_06_pNegCol
      1032 1034 2774 2775 2000 3
      48 1
      358 64 (m9t02_06_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_179 <|
  hr
private theorem m9t02_06_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_06_pPos m9t02_06_pNeg m9t02_06_pPosCol m9t02_06_pNegCol
      1032 1034 2774 2775 2000 3
      48 1
      749 64 m9t02_06_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_06_od3_223 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t02_06_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_06_pPos m9t02_06_pNeg m9t02_06_pPosCol m9t02_06_pNegCol
      1032 1034 2774 2775 2000 3
      48 1
      4 1 m9t02_06_od3_boxes = true :=
  m9t02_06_od3_ok_s0 <|
  m9t02_06_od3_ok_s1 <|
  m9t02_06_od3_ok_s2 <|
  m9t02_06_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
