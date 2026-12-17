/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00bbbCore

/-!
# Mixed Odd Chunk 3 for `[0.518225,0.5184]x[1.39375,1.394]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6p1d_00bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1d_00bbb_od3_0 :
    b6p1d_00bbb_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_1 :
    b6p1d_00bbb_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_2 :
    b6p1d_00bbb_odBoxOk 3
      ⟨259, 261, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_3 :
    b6p1d_00bbb_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_4 :
    b6p1d_00bbb_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_5 :
    b6p1d_00bbb_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_6 :
    b6p1d_00bbb_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_7 :
    b6p1d_00bbb_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_8 :
    b6p1d_00bbb_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_9 :
    b6p1d_00bbb_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_10 :
    b6p1d_00bbb_odBoxOk 3
      ⟨275, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_11 :
    b6p1d_00bbb_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_12 :
    b6p1d_00bbb_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_13 :
    b6p1d_00bbb_odBoxOk 3
      ⟨281, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_14 :
    b6p1d_00bbb_odBoxOk 3
      ⟨283, 284, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_15 :
    b6p1d_00bbb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_16 :
    b6p1d_00bbb_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_17 :
    b6p1d_00bbb_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_18 :
    b6p1d_00bbb_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_19 :
    b6p1d_00bbb_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_20 :
    b6p1d_00bbb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_21 :
    b6p1d_00bbb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_22 :
    b6p1d_00bbb_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_23 :
    b6p1d_00bbb_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_24 :
    b6p1d_00bbb_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_25 :
    b6p1d_00bbb_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_26 :
    b6p1d_00bbb_odBoxOk 3
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_27 :
    b6p1d_00bbb_odBoxOk 3
      ⟨584, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_28 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1170, 1171, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_29 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1171, 1172, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_30 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1172, 1173, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_31 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1173, 1174, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_32 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1174, 1175, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_33 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1175, 1176, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_34 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1176, 1177, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_35 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1177, 1178, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_36 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1178, 1179, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_37 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1179, 1180, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_38 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1180, 1181, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_39 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_40 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_41 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_42 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_43 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_44 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1186, 1187, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_45 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1187, 1188, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_46 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1188, 1189, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_47 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1189, 1190, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_48 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1190, 1191, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_49 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1191, 1192, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_50 :
    b6p1d_00bbb_odBoxOk 3
      ⟨596, 597, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_51 :
    b6p1d_00bbb_odBoxOk 3
      ⟨597, 598, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_52 :
    b6p1d_00bbb_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_53 :
    b6p1d_00bbb_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_54 :
    b6p1d_00bbb_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_55 :
    b6p1d_00bbb_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_56 :
    b6p1d_00bbb_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_57 :
    b6p1d_00bbb_odBoxOk 3
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_58 :
    b6p1d_00bbb_odBoxOk 3
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_59 :
    b6p1d_00bbb_odBoxOk 3
      ⟨605, 606, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_60 :
    b6p1d_00bbb_odBoxOk 3
      ⟨303, 304, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_61 :
    b6p1d_00bbb_odBoxOk 3
      ⟨304, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_62 :
    b6p1d_00bbb_odBoxOk 3
      ⟨305, 306, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_63 :
    b6p1d_00bbb_odBoxOk 3
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_64 :
    b6p1d_00bbb_odBoxOk 3
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_65 :
    b6p1d_00bbb_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_66 :
    b6p1d_00bbb_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_67 :
    b6p1d_00bbb_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_68 :
    b6p1d_00bbb_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_69 :
    b6p1d_00bbb_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_70 :
    b6p1d_00bbb_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_71 :
    b6p1d_00bbb_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_72 :
    b6p1d_00bbb_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_73 :
    b6p1d_00bbb_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_74 :
    b6p1d_00bbb_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_75 :
    b6p1d_00bbb_odBoxOk 3
      ⟨159, 160, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_76 :
    b6p1d_00bbb_odBoxOk 3
      ⟨160, 161, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_77 :
    b6p1d_00bbb_odBoxOk 3
      ⟨161, 162, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_78 :
    b6p1d_00bbb_odBoxOk 3
      ⟨162, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_79 :
    b6p1d_00bbb_odBoxOk 3
      ⟨163, 164, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_80 :
    b6p1d_00bbb_odBoxOk 3
      ⟨164, 165, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_81 :
    b6p1d_00bbb_odBoxOk 3
      ⟨165, 166, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_82 :
    b6p1d_00bbb_odBoxOk 3
      ⟨166, 167, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_83 :
    b6p1d_00bbb_odBoxOk 3
      ⟨167, 168, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_84 :
    b6p1d_00bbb_odBoxOk 3
      ⟨168, 169, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_85 :
    b6p1d_00bbb_odBoxOk 3
      ⟨169, 170, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_86 :
    b6p1d_00bbb_odBoxOk 3
      ⟨170, 171, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_87 :
    b6p1d_00bbb_odBoxOk 3
      ⟨171, 172, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_88 :
    b6p1d_00bbb_odBoxOk 3
      ⟨172, 173, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_89 :
    b6p1d_00bbb_odBoxOk 3
      ⟨173, 174, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_90 :
    b6p1d_00bbb_odBoxOk 3
      ⟨174, 175, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_91 :
    b6p1d_00bbb_odBoxOk 3
      ⟨175, 176, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_92 :
    b6p1d_00bbb_odBoxOk 3
      ⟨176, 177, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_93 :
    b6p1d_00bbb_odBoxOk 3
      ⟨177, 178, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_94 :
    b6p1d_00bbb_odBoxOk 3
      ⟨178, 179, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_95 :
    b6p1d_00bbb_odBoxOk 3
      ⟨358, 359, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_96 :
    b6p1d_00bbb_odBoxOk 3
      ⟨359, 360, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_97 :
    b6p1d_00bbb_odBoxOk 3
      ⟨360, 361, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_98 :
    b6p1d_00bbb_odBoxOk 3
      ⟨361, 362, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_99 :
    b6p1d_00bbb_odBoxOk 3
      ⟨362, 363, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_100 :
    b6p1d_00bbb_odBoxOk 3
      ⟨363, 364, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_101 :
    b6p1d_00bbb_odBoxOk 3
      ⟨364, 365, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_102 :
    b6p1d_00bbb_odBoxOk 3
      ⟨365, 366, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_103 :
    b6p1d_00bbb_odBoxOk 3
      ⟨366, 367, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_104 :
    b6p1d_00bbb_odBoxOk 3
      ⟨367, 368, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_105 :
    b6p1d_00bbb_odBoxOk 3
      ⟨368, 369, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_106 :
    b6p1d_00bbb_odBoxOk 3
      ⟨369, 370, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_107 :
    b6p1d_00bbb_odBoxOk 3
      ⟨370, 371, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_108 :
    b6p1d_00bbb_odBoxOk 3
      ⟨371, 372, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_109 :
    b6p1d_00bbb_odBoxOk 3
      ⟨372, 373, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_110 :
    b6p1d_00bbb_odBoxOk 3
      ⟨373, 374, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_111 :
    b6p1d_00bbb_odBoxOk 3
      ⟨374, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_112 :
    b6p1d_00bbb_odBoxOk 3
      ⟨375, 376, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_113 :
    b6p1d_00bbb_odBoxOk 3
      ⟨376, 377, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_114 :
    b6p1d_00bbb_odBoxOk 3
      ⟨377, 378, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_115 :
    b6p1d_00bbb_odBoxOk 3
      ⟨378, 379, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_116 :
    b6p1d_00bbb_odBoxOk 3
      ⟨379, 380, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_117 :
    b6p1d_00bbb_odBoxOk 3
      ⟨380, 381, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_118 :
    b6p1d_00bbb_odBoxOk 3
      ⟨381, 382, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_119 :
    b6p1d_00bbb_odBoxOk 3
      ⟨382, 383, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_120 :
    b6p1d_00bbb_odBoxOk 3
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_121 :
    b6p1d_00bbb_odBoxOk 3
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_122 :
    b6p1d_00bbb_odBoxOk 3
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_123 :
    b6p1d_00bbb_odBoxOk 3
      ⟨193, 194, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_124 :
    b6p1d_00bbb_odBoxOk 3
      ⟨194, 195, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_125 :
    b6p1d_00bbb_odBoxOk 3
      ⟨195, 196, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_126 :
    b6p1d_00bbb_odBoxOk 3
      ⟨196, 197, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_127 :
    b6p1d_00bbb_odBoxOk 3
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_128 :
    b6p1d_00bbb_odBoxOk 3
      ⟨198, 199, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_129 :
    b6p1d_00bbb_odBoxOk 3
      ⟨199, 200, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_130 :
    b6p1d_00bbb_odBoxOk 3
      ⟨200, 201, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_131 :
    b6p1d_00bbb_odBoxOk 3
      ⟨201, 202, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_132 :
    b6p1d_00bbb_odBoxOk 3
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_133 :
    b6p1d_00bbb_odBoxOk 3
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_134 :
    b6p1d_00bbb_odBoxOk 3
      ⟨204, 205, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_135 :
    b6p1d_00bbb_odBoxOk 3
      ⟨205, 207, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_136 :
    b6p1d_00bbb_odBoxOk 3
      ⟨207, 209, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_137 :
    b6p1d_00bbb_odBoxOk 3
      ⟨209, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_138 :
    b6p1d_00bbb_odBoxOk 3
      ⟨211, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_139 :
    b6p1d_00bbb_odBoxOk 3
      ⟨213, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_140 :
    b6p1d_00bbb_odBoxOk 3
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_141 :
    b6p1d_00bbb_odBoxOk 3
      ⟨217, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_142 :
    b6p1d_00bbb_odBoxOk 3
      ⟨219, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_143 :
    b6p1d_00bbb_odBoxOk 3
      ⟨221, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_144 :
    b6p1d_00bbb_odBoxOk 3
      ⟨223, 225, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_145 :
    b6p1d_00bbb_odBoxOk 3
      ⟨225, 227, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_146 :
    b6p1d_00bbb_odBoxOk 3
      ⟨227, 229, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_147 :
    b6p1d_00bbb_odBoxOk 3
      ⟨229, 231, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_148 :
    b6p1d_00bbb_odBoxOk 3
      ⟨231, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_149 :
    b6p1d_00bbb_odBoxOk 3
      ⟨235, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_150 :
    b6p1d_00bbb_odBoxOk 3
      ⟨239, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_151 :
    b6p1d_00bbb_odBoxOk 3
      ⟨243, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_152 :
    b6p1d_00bbb_odBoxOk 3
      ⟨247, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_153 :
    b6p1d_00bbb_odBoxOk 3
      ⟨251, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_154 :
    b6p1d_00bbb_odBoxOk 3
      ⟨255, 259, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_155 :
    b6p1d_00bbb_odBoxOk 3
      ⟨259, 263, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_156 :
    b6p1d_00bbb_odBoxOk 3
      ⟨263, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_157 :
    b6p1d_00bbb_odBoxOk 3
      ⟨267, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_158 :
    b6p1d_00bbb_odBoxOk 3
      ⟨271, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_159 :
    b6p1d_00bbb_odBoxOk 3
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_160 :
    b6p1d_00bbb_odBoxOk 3
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_161 :
    b6p1d_00bbb_odBoxOk 3
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_162 :
    b6p1d_00bbb_odBoxOk 3
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_163 :
    b6p1d_00bbb_odBoxOk 3
      ⟨291, 295, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_164 :
    b6p1d_00bbb_odBoxOk 3
      ⟨295, 303, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_165 :
    b6p1d_00bbb_odBoxOk 3
      ⟨303, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_166 :
    b6p1d_00bbb_odBoxOk 3
      ⟨311, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_167 :
    b6p1d_00bbb_odBoxOk 3
      ⟨319, 327, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_168 :
    b6p1d_00bbb_odBoxOk 3
      ⟨327, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_169 :
    b6p1d_00bbb_odBoxOk 3
      ⟨335, 343, 32, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_170 :
    b6p1d_00bbb_odBoxOk 3
      ⟨343, 351, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_171 :
    b6p1d_00bbb_odBoxOk 3
      ⟨351, 359, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_172 :
    b6p1d_00bbb_odBoxOk 3
      ⟨359, 367, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_173 :
    b6p1d_00bbb_odBoxOk 3
      ⟨367, 375, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_174 :
    b6p1d_00bbb_odBoxOk 3
      ⟨375, 383, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_175 :
    b6p1d_00bbb_odBoxOk 3
      ⟨383, 391, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_176 :
    b6p1d_00bbb_odBoxOk 3
      ⟨391, 399, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_177 :
    b6p1d_00bbb_odBoxOk 3
      ⟨399, 407, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_178 :
    b6p1d_00bbb_odBoxOk 3
      ⟨407, 415, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_179 :
    b6p1d_00bbb_odBoxOk 3
      ⟨415, 423, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_180 :
    b6p1d_00bbb_odBoxOk 3
      ⟨423, 439, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_181 :
    b6p1d_00bbb_odBoxOk 3
      ⟨439, 455, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_182 :
    b6p1d_00bbb_odBoxOk 3
      ⟨455, 471, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_183 :
    b6p1d_00bbb_odBoxOk 3
      ⟨471, 487, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_184 :
    b6p1d_00bbb_odBoxOk 3
      ⟨487, 503, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_185 :
    b6p1d_00bbb_odBoxOk 3
      ⟨503, 519, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_186 :
    b6p1d_00bbb_odBoxOk 3
      ⟨519, 535, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_187 :
    b6p1d_00bbb_odBoxOk 3
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_188 :
    b6p1d_00bbb_odBoxOk 3
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_189 :
    b6p1d_00bbb_odBoxOk 3
      ⟨567, 583, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_190 :
    b6p1d_00bbb_odBoxOk 3
      ⟨583, 599, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_191 :
    b6p1d_00bbb_odBoxOk 3
      ⟨599, 615, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_192 :
    b6p1d_00bbb_odBoxOk 3
      ⟨615, 647, 32, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_193 :
    b6p1d_00bbb_odBoxOk 3
      ⟨647, 679, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_194 :
    b6p1d_00bbb_odBoxOk 3
      ⟨679, 711, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_195 :
    b6p1d_00bbb_odBoxOk 3
      ⟨711, 743, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_196 :
    b6p1d_00bbb_odBoxOk 3
      ⟨743, 775, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_197 :
    b6p1d_00bbb_odBoxOk 3
      ⟨775, 807, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_198 :
    b6p1d_00bbb_odBoxOk 3
      ⟨807, 839, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_199 :
    b6p1d_00bbb_odBoxOk 3
      ⟨839, 871, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_200 :
    b6p1d_00bbb_odBoxOk 3
      ⟨871, 903, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_201 :
    b6p1d_00bbb_odBoxOk 3
      ⟨903, 935, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_202 :
    b6p1d_00bbb_odBoxOk 3
      ⟨935, 999, 32, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_203 :
    b6p1d_00bbb_odBoxOk 3
      ⟨999, 1063, 32, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_204 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1063, 1127, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_205 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1127, 1191, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_206 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1191, 1255, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_207 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1255, 1319, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_208 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1319, 1383, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_209 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1383, 1447, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_210 :
    b6p1d_00bbb_odBoxOk 3
      ⟨1447, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_pPos b6p1d_00bbb_pNeg b6p1d_00bbb_pPosCol b6p1d_00bbb_pNegCol
      20729 20736 55750 55760 40000 3
      48 1
      606 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_pPos b6p1d_00bbb_pNeg b6p1d_00bbb_pPosCol b6p1d_00bbb_pNegCol
      20729 20736 55750 55760 40000 3
      48 1
      4 1 (b6p1d_00bbb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_59 <|
  hr
private theorem b6p1d_00bbb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_pPos b6p1d_00bbb_pNeg b6p1d_00bbb_pPosCol b6p1d_00bbb_pNegCol
      20729 20736 55750 55760 40000 3
      48 1
      383 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_pPos b6p1d_00bbb_pNeg b6p1d_00bbb_pPosCol b6p1d_00bbb_pNegCol
      20729 20736 55750 55760 40000 3
      48 1
      606 128 (b6p1d_00bbb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_119 <|
  hr
private theorem b6p1d_00bbb_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_pPos b6p1d_00bbb_pNeg b6p1d_00bbb_pPosCol b6p1d_00bbb_pNegCol
      20729 20736 55750 55760 40000 3
      48 1
      423 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_pPos b6p1d_00bbb_pNeg b6p1d_00bbb_pPosCol b6p1d_00bbb_pNegCol
      20729 20736 55750 55760 40000 3
      48 1
      383 64 (b6p1d_00bbb_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_179 <|
  hr
private theorem b6p1d_00bbb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_pPos b6p1d_00bbb_pNeg b6p1d_00bbb_pPosCol b6p1d_00bbb_pNegCol
      20729 20736 55750 55760 40000 3
      48 1
      423 32 b6p1d_00bbb_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_od3_210 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6p1d_00bbb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_pPos b6p1d_00bbb_pNeg b6p1d_00bbb_pPosCol b6p1d_00bbb_pNegCol
      20729 20736 55750 55760 40000 3
      48 1
      4 1 b6p1d_00bbb_od3_boxes = true :=
  b6p1d_00bbb_od3_ok_s0 <|
  b6p1d_00bbb_od3_ok_s1 <|
  b6p1d_00bbb_od3_ok_s2 <|
  b6p1d_00bbb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
