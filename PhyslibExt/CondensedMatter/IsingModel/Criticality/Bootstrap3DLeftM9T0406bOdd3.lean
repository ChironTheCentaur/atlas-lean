/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0406bCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.517]x[1.391,1.3915]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t04_06b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04_06b_od3_0 :
    m9t04_06b_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_1 :
    m9t04_06b_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_2 :
    m9t04_06b_odBoxOk 3
      ⟨259, 261, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_3 :
    m9t04_06b_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_4 :
    m9t04_06b_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_5 :
    m9t04_06b_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_6 :
    m9t04_06b_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_7 :
    m9t04_06b_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_8 :
    m9t04_06b_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_9 :
    m9t04_06b_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_10 :
    m9t04_06b_odBoxOk 3
      ⟨275, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_11 :
    m9t04_06b_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_12 :
    m9t04_06b_odBoxOk 3
      ⟨279, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_13 :
    m9t04_06b_odBoxOk 3
      ⟨281, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_14 :
    m9t04_06b_odBoxOk 3
      ⟨283, 285, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_15 :
    m9t04_06b_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_16 :
    m9t04_06b_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_17 :
    m9t04_06b_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_18 :
    m9t04_06b_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_19 :
    m9t04_06b_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_20 :
    m9t04_06b_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_21 :
    m9t04_06b_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_22 :
    m9t04_06b_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_23 :
    m9t04_06b_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_24 :
    m9t04_06b_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_25 :
    m9t04_06b_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_26 :
    m9t04_06b_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_27 :
    m9t04_06b_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_28 :
    m9t04_06b_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_29 :
    m9t04_06b_odBoxOk 3
      ⟨1174, 1175, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_30 :
    m9t04_06b_odBoxOk 3
      ⟨1175, 1176, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_31 :
    m9t04_06b_odBoxOk 3
      ⟨1176, 1177, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_32 :
    m9t04_06b_odBoxOk 3
      ⟨1177, 1178, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_33 :
    m9t04_06b_odBoxOk 3
      ⟨1178, 1179, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_34 :
    m9t04_06b_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_35 :
    m9t04_06b_odBoxOk 3
      ⟨1180, 1181, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_36 :
    m9t04_06b_odBoxOk 3
      ⟨1181, 1182, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_37 :
    m9t04_06b_odBoxOk 3
      ⟨1182, 1183, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_38 :
    m9t04_06b_odBoxOk 3
      ⟨1183, 1184, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_39 :
    m9t04_06b_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_40 :
    m9t04_06b_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_41 :
    m9t04_06b_odBoxOk 3
      ⟨1186, 1187, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_42 :
    m9t04_06b_odBoxOk 3
      ⟨1187, 1188, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_43 :
    m9t04_06b_odBoxOk 3
      ⟨1188, 1189, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_44 :
    m9t04_06b_odBoxOk 3
      ⟨1189, 1190, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_45 :
    m9t04_06b_odBoxOk 3
      ⟨1190, 1191, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_46 :
    m9t04_06b_odBoxOk 3
      ⟨1191, 1192, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_47 :
    m9t04_06b_odBoxOk 3
      ⟨1192, 1193, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_48 :
    m9t04_06b_odBoxOk 3
      ⟨1193, 1194, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_49 :
    m9t04_06b_odBoxOk 3
      ⟨597, 598, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_50 :
    m9t04_06b_odBoxOk 3
      ⟨598, 599, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_51 :
    m9t04_06b_odBoxOk 3
      ⟨599, 600, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_52 :
    m9t04_06b_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_53 :
    m9t04_06b_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_54 :
    m9t04_06b_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_55 :
    m9t04_06b_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_56 :
    m9t04_06b_odBoxOk 3
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_57 :
    m9t04_06b_odBoxOk 3
      ⟨605, 606, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_58 :
    m9t04_06b_odBoxOk 3
      ⟨303, 304, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_59 :
    m9t04_06b_odBoxOk 3
      ⟨304, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_60 :
    m9t04_06b_odBoxOk 3
      ⟨305, 306, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_61 :
    m9t04_06b_odBoxOk 3
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_62 :
    m9t04_06b_odBoxOk 3
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_63 :
    m9t04_06b_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_64 :
    m9t04_06b_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_65 :
    m9t04_06b_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_66 :
    m9t04_06b_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_67 :
    m9t04_06b_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_68 :
    m9t04_06b_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_69 :
    m9t04_06b_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_70 :
    m9t04_06b_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_71 :
    m9t04_06b_odBoxOk 3
      ⟨158, 159, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_72 :
    m9t04_06b_odBoxOk 3
      ⟨159, 160, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_73 :
    m9t04_06b_odBoxOk 3
      ⟨160, 161, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_74 :
    m9t04_06b_odBoxOk 3
      ⟨161, 162, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_75 :
    m9t04_06b_odBoxOk 3
      ⟨162, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_76 :
    m9t04_06b_odBoxOk 3
      ⟨163, 164, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_77 :
    m9t04_06b_odBoxOk 3
      ⟨164, 165, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_78 :
    m9t04_06b_odBoxOk 3
      ⟨165, 166, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_79 :
    m9t04_06b_odBoxOk 3
      ⟨166, 167, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_80 :
    m9t04_06b_odBoxOk 3
      ⟨167, 168, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_81 :
    m9t04_06b_odBoxOk 3
      ⟨168, 169, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_82 :
    m9t04_06b_odBoxOk 3
      ⟨169, 170, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_83 :
    m9t04_06b_odBoxOk 3
      ⟨170, 171, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_84 :
    m9t04_06b_odBoxOk 3
      ⟨171, 172, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_85 :
    m9t04_06b_odBoxOk 3
      ⟨172, 173, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_86 :
    m9t04_06b_odBoxOk 3
      ⟨173, 174, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_87 :
    m9t04_06b_odBoxOk 3
      ⟨174, 175, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_88 :
    m9t04_06b_odBoxOk 3
      ⟨175, 176, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_89 :
    m9t04_06b_odBoxOk 3
      ⟨176, 177, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_90 :
    m9t04_06b_odBoxOk 3
      ⟨177, 178, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_91 :
    m9t04_06b_odBoxOk 3
      ⟨178, 179, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_92 :
    m9t04_06b_odBoxOk 3
      ⟨179, 180, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_93 :
    m9t04_06b_odBoxOk 3
      ⟨180, 181, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_94 :
    m9t04_06b_odBoxOk 3
      ⟨181, 182, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_95 :
    m9t04_06b_odBoxOk 3
      ⟨182, 183, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_96 :
    m9t04_06b_odBoxOk 3
      ⟨183, 184, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_97 :
    m9t04_06b_odBoxOk 3
      ⟨184, 185, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_98 :
    m9t04_06b_odBoxOk 3
      ⟨370, 371, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_99 :
    m9t04_06b_odBoxOk 3
      ⟨371, 372, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_100 :
    m9t04_06b_odBoxOk 3
      ⟨372, 373, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_101 :
    m9t04_06b_odBoxOk 3
      ⟨373, 374, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_102 :
    m9t04_06b_odBoxOk 3
      ⟨374, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_103 :
    m9t04_06b_odBoxOk 3
      ⟨375, 376, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_104 :
    m9t04_06b_odBoxOk 3
      ⟨376, 377, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_105 :
    m9t04_06b_odBoxOk 3
      ⟨377, 378, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_106 :
    m9t04_06b_odBoxOk 3
      ⟨378, 379, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_107 :
    m9t04_06b_odBoxOk 3
      ⟨379, 380, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_108 :
    m9t04_06b_odBoxOk 3
      ⟨380, 381, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_109 :
    m9t04_06b_odBoxOk 3
      ⟨381, 382, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_110 :
    m9t04_06b_odBoxOk 3
      ⟨382, 383, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_111 :
    m9t04_06b_odBoxOk 3
      ⟨383, 384, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_112 :
    m9t04_06b_odBoxOk 3
      ⟨384, 385, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_113 :
    m9t04_06b_odBoxOk 3
      ⟨385, 386, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_114 :
    m9t04_06b_odBoxOk 3
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_115 :
    m9t04_06b_odBoxOk 3
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_116 :
    m9t04_06b_odBoxOk 3
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_117 :
    m9t04_06b_odBoxOk 3
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_118 :
    m9t04_06b_odBoxOk 3
      ⟨390, 391, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_119 :
    m9t04_06b_odBoxOk 3
      ⟨391, 392, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_120 :
    m9t04_06b_odBoxOk 3
      ⟨392, 393, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_121 :
    m9t04_06b_odBoxOk 3
      ⟨393, 394, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_122 :
    m9t04_06b_odBoxOk 3
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_123 :
    m9t04_06b_odBoxOk 3
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_124 :
    m9t04_06b_odBoxOk 3
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_125 :
    m9t04_06b_odBoxOk 3
      ⟨397, 399, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_126 :
    m9t04_06b_odBoxOk 3
      ⟨399, 401, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_127 :
    m9t04_06b_odBoxOk 3
      ⟨401, 403, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_128 :
    m9t04_06b_odBoxOk 3
      ⟨403, 405, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_129 :
    m9t04_06b_odBoxOk 3
      ⟨405, 407, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_130 :
    m9t04_06b_odBoxOk 3
      ⟨407, 409, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_131 :
    m9t04_06b_odBoxOk 3
      ⟨409, 411, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_132 :
    m9t04_06b_odBoxOk 3
      ⟨411, 413, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_133 :
    m9t04_06b_odBoxOk 3
      ⟨413, 415, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_134 :
    m9t04_06b_odBoxOk 3
      ⟨415, 417, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_135 :
    m9t04_06b_odBoxOk 3
      ⟨417, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_136 :
    m9t04_06b_odBoxOk 3
      ⟨419, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_137 :
    m9t04_06b_odBoxOk 3
      ⟨423, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_138 :
    m9t04_06b_odBoxOk 3
      ⟨427, 431, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_139 :
    m9t04_06b_odBoxOk 3
      ⟨431, 435, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_140 :
    m9t04_06b_odBoxOk 3
      ⟨435, 439, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_141 :
    m9t04_06b_odBoxOk 3
      ⟨439, 443, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_142 :
    m9t04_06b_odBoxOk 3
      ⟨443, 447, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_143 :
    m9t04_06b_odBoxOk 3
      ⟨447, 451, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_144 :
    m9t04_06b_odBoxOk 3
      ⟨451, 455, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_145 :
    m9t04_06b_odBoxOk 3
      ⟨455, 459, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_146 :
    m9t04_06b_odBoxOk 3
      ⟨459, 463, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_147 :
    m9t04_06b_odBoxOk 3
      ⟨463, 467, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_148 :
    m9t04_06b_odBoxOk 3
      ⟨467, 471, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_149 :
    m9t04_06b_odBoxOk 3
      ⟨471, 479, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_150 :
    m9t04_06b_odBoxOk 3
      ⟨479, 487, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_151 :
    m9t04_06b_odBoxOk 3
      ⟨487, 495, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_152 :
    m9t04_06b_odBoxOk 3
      ⟨495, 503, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_153 :
    m9t04_06b_odBoxOk 3
      ⟨503, 511, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_154 :
    m9t04_06b_odBoxOk 3
      ⟨511, 519, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_155 :
    m9t04_06b_odBoxOk 3
      ⟨519, 527, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_156 :
    m9t04_06b_odBoxOk 3
      ⟨527, 535, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_157 :
    m9t04_06b_odBoxOk 3
      ⟨535, 543, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_158 :
    m9t04_06b_odBoxOk 3
      ⟨543, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_159 :
    m9t04_06b_odBoxOk 3
      ⟨551, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_160 :
    m9t04_06b_odBoxOk 3
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_161 :
    m9t04_06b_odBoxOk 3
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_162 :
    m9t04_06b_odBoxOk 3
      ⟨575, 583, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_163 :
    m9t04_06b_odBoxOk 3
      ⟨583, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_164 :
    m9t04_06b_odBoxOk 3
      ⟨591, 607, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_165 :
    m9t04_06b_odBoxOk 3
      ⟨607, 623, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_166 :
    m9t04_06b_odBoxOk 3
      ⟨623, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_167 :
    m9t04_06b_odBoxOk 3
      ⟨639, 655, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_168 :
    m9t04_06b_odBoxOk 3
      ⟨655, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_169 :
    m9t04_06b_odBoxOk 3
      ⟨671, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_170 :
    m9t04_06b_odBoxOk 3
      ⟨687, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_171 :
    m9t04_06b_odBoxOk 3
      ⟨703, 719, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_172 :
    m9t04_06b_odBoxOk 3
      ⟨719, 735, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_173 :
    m9t04_06b_odBoxOk 3
      ⟨735, 751, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_174 :
    m9t04_06b_odBoxOk 3
      ⟨751, 767, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_175 :
    m9t04_06b_odBoxOk 3
      ⟨767, 783, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_176 :
    m9t04_06b_odBoxOk 3
      ⟨783, 799, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_177 :
    m9t04_06b_odBoxOk 3
      ⟨799, 815, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_178 :
    m9t04_06b_odBoxOk 3
      ⟨815, 831, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_179 :
    m9t04_06b_odBoxOk 3
      ⟨831, 847, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_180 :
    m9t04_06b_odBoxOk 3
      ⟨847, 863, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_181 :
    m9t04_06b_odBoxOk 3
      ⟨863, 895, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_182 :
    m9t04_06b_odBoxOk 3
      ⟨895, 927, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_183 :
    m9t04_06b_odBoxOk 3
      ⟨927, 959, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_184 :
    m9t04_06b_odBoxOk 3
      ⟨959, 991, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_185 :
    m9t04_06b_odBoxOk 3
      ⟨991, 1023, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_186 :
    m9t04_06b_odBoxOk 3
      ⟨1023, 1055, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_187 :
    m9t04_06b_odBoxOk 3
      ⟨1055, 1087, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_188 :
    m9t04_06b_odBoxOk 3
      ⟨1087, 1119, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_189 :
    m9t04_06b_odBoxOk 3
      ⟨1119, 1151, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_190 :
    m9t04_06b_odBoxOk 3
      ⟨1151, 1183, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_191 :
    m9t04_06b_odBoxOk 3
      ⟨1183, 1215, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_192 :
    m9t04_06b_odBoxOk 3
      ⟨1215, 1247, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_193 :
    m9t04_06b_odBoxOk 3
      ⟨1247, 1279, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_194 :
    m9t04_06b_odBoxOk 3
      ⟨1279, 1311, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_195 :
    m9t04_06b_odBoxOk 3
      ⟨1311, 1343, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_196 :
    m9t04_06b_odBoxOk 3
      ⟨1343, 1407, 64, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_197 :
    m9t04_06b_odBoxOk 3
      ⟨1407, 1471, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_198 :
    m9t04_06b_odBoxOk 3
      ⟨1471, 1535, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_199 :
    m9t04_06b_odBoxOk 3
      ⟨1535, 1599, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_200 :
    m9t04_06b_odBoxOk 3
      ⟨1599, 1663, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_201 :
    m9t04_06b_odBoxOk 3
      ⟨1663, 1727, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_202 :
    m9t04_06b_odBoxOk 3
      ⟨1727, 1791, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_203 :
    m9t04_06b_odBoxOk 3
      ⟨1791, 1855, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_204 :
    m9t04_06b_odBoxOk 3
      ⟨1855, 1919, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_205 :
    m9t04_06b_odBoxOk 3
      ⟨1919, 1983, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_206 :
    m9t04_06b_odBoxOk 3
      ⟨1983, 2047, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_207 :
    m9t04_06b_odBoxOk 3
      ⟨2047, 2111, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_208 :
    m9t04_06b_odBoxOk 3
      ⟨2111, 2175, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_209 :
    m9t04_06b_odBoxOk 3
      ⟨2175, 2303, 64, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_210 :
    m9t04_06b_odBoxOk 3
      ⟨2303, 2431, 64, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_211 :
    m9t04_06b_odBoxOk 3
      ⟨2431, 2559, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_212 :
    m9t04_06b_odBoxOk 3
      ⟨2559, 2687, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_213 :
    m9t04_06b_odBoxOk 3
      ⟨2687, 2815, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_214 :
    m9t04_06b_odBoxOk 3
      ⟨2815, 2943, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_215 :
    m9t04_06b_odBoxOk 3
      ⟨2943, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_06b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 3
      48 1
      305 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 3
      48 1
      4 1 (m9t04_06b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_59 <|
  hr
private theorem m9t04_06b_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 3
      48 1
      392 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 3
      48 1
      305 64 (m9t04_06b_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_119 <|
  hr
private theorem m9t04_06b_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 3
      48 1
      847 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 3
      48 1
      392 64 (m9t04_06b_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_179 <|
  hr
private theorem m9t04_06b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 3
      48 1
      847 64 m9t04_06b_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_06b_od3_215 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t04_06b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_06b_pPos m9t04_06b_pNeg m9t04_06b_pPosCol m9t04_06b_pNegCol
      1033 1034 2782 2783 2000 3
      48 1
      4 1 m9t04_06b_od3_boxes = true :=
  m9t04_06b_od3_ok_s0 <|
  m9t04_06b_od3_ok_s1 <|
  m9t04_06b_od3_ok_s2 <|
  m9t04_06b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
