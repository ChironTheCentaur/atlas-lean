/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A02Core

/-!
# Mixed Odd Chunk 3 for `[0.517,0.51735]x[1.3985,1.39875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r3a_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_02_od3_0 :
    b6r3a_02_odBoxOk 3
      ⟨256, 257, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_1 :
    b6r3a_02_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_2 :
    b6r3a_02_odBoxOk 3
      ⟨259, 261, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_3 :
    b6r3a_02_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_4 :
    b6r3a_02_odBoxOk 3
      ⟨263, 265, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_5 :
    b6r3a_02_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_6 :
    b6r3a_02_odBoxOk 3
      ⟨267, 269, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_7 :
    b6r3a_02_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_8 :
    b6r3a_02_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_9 :
    b6r3a_02_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_10 :
    b6r3a_02_odBoxOk 3
      ⟨275, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_11 :
    b6r3a_02_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_12 :
    b6r3a_02_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_13 :
    b6r3a_02_odBoxOk 3
      ⟨281, 283, 64, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_14 :
    b6r3a_02_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_15 :
    b6r3a_02_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_16 :
    b6r3a_02_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_17 :
    b6r3a_02_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_18 :
    b6r3a_02_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_19 :
    b6r3a_02_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_20 :
    b6r3a_02_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_21 :
    b6r3a_02_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_22 :
    b6r3a_02_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_23 :
    b6r3a_02_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_24 :
    b6r3a_02_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_25 :
    b6r3a_02_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_26 :
    b6r3a_02_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_27 :
    b6r3a_02_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_28 :
    b6r3a_02_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_29 :
    b6r3a_02_odBoxOk 3
      ⟨586, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_30 :
    b6r3a_02_odBoxOk 3
      ⟨587, 588, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_31 :
    b6r3a_02_odBoxOk 3
      ⟨588, 589, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_32 :
    b6r3a_02_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_33 :
    b6r3a_02_odBoxOk 3
      ⟨1179, 1180, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_34 :
    b6r3a_02_odBoxOk 3
      ⟨1180, 1181, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_35 :
    b6r3a_02_odBoxOk 3
      ⟨1181, 1182, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_36 :
    b6r3a_02_odBoxOk 3
      ⟨1182, 1183, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_37 :
    b6r3a_02_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_38 :
    b6r3a_02_odBoxOk 3
      ⟨1184, 1185, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_39 :
    b6r3a_02_odBoxOk 3
      ⟨1185, 1186, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_40 :
    b6r3a_02_odBoxOk 3
      ⟨1186, 1187, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_41 :
    b6r3a_02_odBoxOk 3
      ⟨1187, 1188, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_42 :
    b6r3a_02_odBoxOk 3
      ⟨1188, 1189, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_43 :
    b6r3a_02_odBoxOk 3
      ⟨1189, 1190, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_44 :
    b6r3a_02_odBoxOk 3
      ⟨1190, 1191, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_45 :
    b6r3a_02_odBoxOk 3
      ⟨1191, 1192, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_46 :
    b6r3a_02_odBoxOk 3
      ⟨1192, 1193, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_47 :
    b6r3a_02_odBoxOk 3
      ⟨1193, 1194, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_48 :
    b6r3a_02_odBoxOk 3
      ⟨1194, 1195, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_49 :
    b6r3a_02_odBoxOk 3
      ⟨1195, 1196, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_50 :
    b6r3a_02_odBoxOk 3
      ⟨1196, 1197, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_51 :
    b6r3a_02_odBoxOk 3
      ⟨1197, 1198, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_52 :
    b6r3a_02_odBoxOk 3
      ⟨599, 600, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_53 :
    b6r3a_02_odBoxOk 3
      ⟨600, 601, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_54 :
    b6r3a_02_odBoxOk 3
      ⟨601, 602, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_55 :
    b6r3a_02_odBoxOk 3
      ⟨602, 603, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_56 :
    b6r3a_02_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_57 :
    b6r3a_02_odBoxOk 3
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_58 :
    b6r3a_02_odBoxOk 3
      ⟨605, 606, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_59 :
    b6r3a_02_odBoxOk 3
      ⟨606, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_60 :
    b6r3a_02_odBoxOk 3
      ⟨607, 608, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_61 :
    b6r3a_02_odBoxOk 3
      ⟨608, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_62 :
    b6r3a_02_odBoxOk 3
      ⟨609, 610, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_63 :
    b6r3a_02_odBoxOk 3
      ⟨610, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_64 :
    b6r3a_02_odBoxOk 3
      ⟨611, 612, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_65 :
    b6r3a_02_odBoxOk 3
      ⟨306, 307, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_66 :
    b6r3a_02_odBoxOk 3
      ⟨307, 308, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_67 :
    b6r3a_02_odBoxOk 3
      ⟨308, 309, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_68 :
    b6r3a_02_odBoxOk 3
      ⟨309, 310, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_69 :
    b6r3a_02_odBoxOk 3
      ⟨310, 311, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_70 :
    b6r3a_02_odBoxOk 3
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_71 :
    b6r3a_02_odBoxOk 3
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_72 :
    b6r3a_02_odBoxOk 3
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_73 :
    b6r3a_02_odBoxOk 3
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_74 :
    b6r3a_02_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_75 :
    b6r3a_02_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_76 :
    b6r3a_02_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_77 :
    b6r3a_02_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_78 :
    b6r3a_02_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_79 :
    b6r3a_02_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_80 :
    b6r3a_02_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_81 :
    b6r3a_02_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_82 :
    b6r3a_02_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_83 :
    b6r3a_02_odBoxOk 3
      ⟨162, 163, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_84 :
    b6r3a_02_odBoxOk 3
      ⟨163, 164, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_85 :
    b6r3a_02_odBoxOk 3
      ⟨164, 165, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_86 :
    b6r3a_02_odBoxOk 3
      ⟨165, 166, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_87 :
    b6r3a_02_odBoxOk 3
      ⟨166, 167, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_88 :
    b6r3a_02_odBoxOk 3
      ⟨167, 168, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_89 :
    b6r3a_02_odBoxOk 3
      ⟨168, 169, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_90 :
    b6r3a_02_odBoxOk 3
      ⟨169, 170, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_91 :
    b6r3a_02_odBoxOk 3
      ⟨170, 171, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_92 :
    b6r3a_02_odBoxOk 3
      ⟨171, 172, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_93 :
    b6r3a_02_odBoxOk 3
      ⟨172, 173, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_94 :
    b6r3a_02_odBoxOk 3
      ⟨173, 174, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_95 :
    b6r3a_02_odBoxOk 3
      ⟨174, 175, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_96 :
    b6r3a_02_odBoxOk 3
      ⟨175, 176, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_97 :
    b6r3a_02_odBoxOk 3
      ⟨176, 177, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_98 :
    b6r3a_02_odBoxOk 3
      ⟨177, 178, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_99 :
    b6r3a_02_odBoxOk 3
      ⟨178, 179, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_100 :
    b6r3a_02_odBoxOk 3
      ⟨179, 180, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_101 :
    b6r3a_02_odBoxOk 3
      ⟨180, 181, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_102 :
    b6r3a_02_odBoxOk 3
      ⟨181, 182, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_103 :
    b6r3a_02_odBoxOk 3
      ⟨182, 183, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_104 :
    b6r3a_02_odBoxOk 3
      ⟨183, 184, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_105 :
    b6r3a_02_odBoxOk 3
      ⟨184, 185, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_106 :
    b6r3a_02_odBoxOk 3
      ⟨185, 186, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_107 :
    b6r3a_02_odBoxOk 3
      ⟨186, 187, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_108 :
    b6r3a_02_odBoxOk 3
      ⟨187, 188, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_109 :
    b6r3a_02_odBoxOk 3
      ⟨188, 189, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_110 :
    b6r3a_02_odBoxOk 3
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_111 :
    b6r3a_02_odBoxOk 3
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_112 :
    b6r3a_02_odBoxOk 3
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_113 :
    b6r3a_02_odBoxOk 3
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_114 :
    b6r3a_02_odBoxOk 3
      ⟨193, 194, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_115 :
    b6r3a_02_odBoxOk 3
      ⟨194, 195, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_116 :
    b6r3a_02_odBoxOk 3
      ⟨195, 196, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_117 :
    b6r3a_02_odBoxOk 3
      ⟨196, 197, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_118 :
    b6r3a_02_odBoxOk 3
      ⟨197, 198, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_119 :
    b6r3a_02_odBoxOk 3
      ⟨198, 199, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_120 :
    b6r3a_02_odBoxOk 3
      ⟨199, 200, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_121 :
    b6r3a_02_odBoxOk 3
      ⟨400, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_122 :
    b6r3a_02_odBoxOk 3
      ⟨401, 402, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_123 :
    b6r3a_02_odBoxOk 3
      ⟨402, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_124 :
    b6r3a_02_odBoxOk 3
      ⟨403, 404, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_125 :
    b6r3a_02_odBoxOk 3
      ⟨404, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_126 :
    b6r3a_02_odBoxOk 3
      ⟨405, 406, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_127 :
    b6r3a_02_odBoxOk 3
      ⟨406, 407, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_128 :
    b6r3a_02_odBoxOk 3
      ⟨407, 408, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_129 :
    b6r3a_02_odBoxOk 3
      ⟨408, 409, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_130 :
    b6r3a_02_odBoxOk 3
      ⟨409, 410, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_131 :
    b6r3a_02_odBoxOk 3
      ⟨410, 411, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_132 :
    b6r3a_02_odBoxOk 3
      ⟨411, 412, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_133 :
    b6r3a_02_odBoxOk 3
      ⟨412, 413, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_134 :
    b6r3a_02_odBoxOk 3
      ⟨413, 414, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_135 :
    b6r3a_02_odBoxOk 3
      ⟨414, 415, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_136 :
    b6r3a_02_odBoxOk 3
      ⟨415, 416, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_137 :
    b6r3a_02_odBoxOk 3
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_138 :
    b6r3a_02_odBoxOk 3
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_139 :
    b6r3a_02_odBoxOk 3
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_140 :
    b6r3a_02_odBoxOk 3
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_141 :
    b6r3a_02_odBoxOk 3
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_142 :
    b6r3a_02_odBoxOk 3
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_143 :
    b6r3a_02_odBoxOk 3
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_144 :
    b6r3a_02_odBoxOk 3
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_145 :
    b6r3a_02_odBoxOk 3
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_146 :
    b6r3a_02_odBoxOk 3
      ⟨425, 426, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_147 :
    b6r3a_02_odBoxOk 3
      ⟨426, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_148 :
    b6r3a_02_odBoxOk 3
      ⟨427, 428, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_149 :
    b6r3a_02_odBoxOk 3
      ⟨428, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_150 :
    b6r3a_02_odBoxOk 3
      ⟨429, 430, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_151 :
    b6r3a_02_odBoxOk 3
      ⟨430, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_152 :
    b6r3a_02_odBoxOk 3
      ⟨431, 432, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_153 :
    b6r3a_02_odBoxOk 3
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_154 :
    b6r3a_02_odBoxOk 3
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_155 :
    b6r3a_02_odBoxOk 3
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_156 :
    b6r3a_02_odBoxOk 3
      ⟨435, 436, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_157 :
    b6r3a_02_odBoxOk 3
      ⟨436, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_158 :
    b6r3a_02_odBoxOk 3
      ⟨437, 438, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_159 :
    b6r3a_02_odBoxOk 3
      ⟨438, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_160 :
    b6r3a_02_odBoxOk 3
      ⟨439, 440, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_161 :
    b6r3a_02_odBoxOk 3
      ⟨440, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_162 :
    b6r3a_02_odBoxOk 3
      ⟨441, 442, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_163 :
    b6r3a_02_odBoxOk 3
      ⟨442, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_164 :
    b6r3a_02_odBoxOk 3
      ⟨443, 444, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_165 :
    b6r3a_02_odBoxOk 3
      ⟨444, 445, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_166 :
    b6r3a_02_odBoxOk 3
      ⟨445, 446, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_167 :
    b6r3a_02_odBoxOk 3
      ⟨446, 447, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_168 :
    b6r3a_02_odBoxOk 3
      ⟨447, 448, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_169 :
    b6r3a_02_odBoxOk 3
      ⟨448, 449, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_170 :
    b6r3a_02_odBoxOk 3
      ⟨449, 450, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_171 :
    b6r3a_02_odBoxOk 3
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_172 :
    b6r3a_02_odBoxOk 3
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_173 :
    b6r3a_02_odBoxOk 3
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_174 :
    b6r3a_02_odBoxOk 3
      ⟨453, 454, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_175 :
    b6r3a_02_odBoxOk 3
      ⟨454, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_176 :
    b6r3a_02_odBoxOk 3
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_177 :
    b6r3a_02_odBoxOk 3
      ⟨456, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_178 :
    b6r3a_02_odBoxOk 3
      ⟨457, 458, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_179 :
    b6r3a_02_odBoxOk 3
      ⟨458, 459, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_180 :
    b6r3a_02_odBoxOk 3
      ⟨459, 460, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_181 :
    b6r3a_02_odBoxOk 3
      ⟨460, 461, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_182 :
    b6r3a_02_odBoxOk 3
      ⟨461, 462, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_183 :
    b6r3a_02_odBoxOk 3
      ⟨462, 463, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_184 :
    b6r3a_02_odBoxOk 3
      ⟨463, 464, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_185 :
    b6r3a_02_odBoxOk 3
      ⟨464, 465, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_186 :
    b6r3a_02_odBoxOk 3
      ⟨465, 466, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_187 :
    b6r3a_02_odBoxOk 3
      ⟨466, 467, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_188 :
    b6r3a_02_odBoxOk 3
      ⟨467, 468, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_189 :
    b6r3a_02_odBoxOk 3
      ⟨468, 469, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_190 :
    b6r3a_02_odBoxOk 3
      ⟨469, 470, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_191 :
    b6r3a_02_odBoxOk 3
      ⟨470, 471, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_192 :
    b6r3a_02_odBoxOk 3
      ⟨471, 472, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_193 :
    b6r3a_02_odBoxOk 3
      ⟨472, 473, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_194 :
    b6r3a_02_odBoxOk 3
      ⟨473, 474, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_195 :
    b6r3a_02_odBoxOk 3
      ⟨474, 475, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_196 :
    b6r3a_02_odBoxOk 3
      ⟨475, 476, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_197 :
    b6r3a_02_odBoxOk 3
      ⟨476, 477, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_198 :
    b6r3a_02_odBoxOk 3
      ⟨477, 478, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_199 :
    b6r3a_02_odBoxOk 3
      ⟨478, 479, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_200 :
    b6r3a_02_odBoxOk 3
      ⟨479, 480, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_201 :
    b6r3a_02_odBoxOk 3
      ⟨480, 481, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_202 :
    b6r3a_02_odBoxOk 3
      ⟨481, 482, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_203 :
    b6r3a_02_odBoxOk 3
      ⟨482, 483, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_204 :
    b6r3a_02_odBoxOk 3
      ⟨483, 484, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_205 :
    b6r3a_02_odBoxOk 3
      ⟨484, 485, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_206 :
    b6r3a_02_odBoxOk 3
      ⟨485, 486, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_207 :
    b6r3a_02_odBoxOk 3
      ⟨486, 487, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_208 :
    b6r3a_02_odBoxOk 3
      ⟨487, 488, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_209 :
    b6r3a_02_odBoxOk 3
      ⟨488, 489, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_210 :
    b6r3a_02_odBoxOk 3
      ⟨489, 490, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_211 :
    b6r3a_02_odBoxOk 3
      ⟨490, 491, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_212 :
    b6r3a_02_odBoxOk 3
      ⟨491, 492, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_213 :
    b6r3a_02_odBoxOk 3
      ⟨492, 493, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_214 :
    b6r3a_02_odBoxOk 3
      ⟨493, 494, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_215 :
    b6r3a_02_odBoxOk 3
      ⟨494, 495, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_216 :
    b6r3a_02_odBoxOk 3
      ⟨495, 496, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_217 :
    b6r3a_02_odBoxOk 3
      ⟨496, 497, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_218 :
    b6r3a_02_odBoxOk 3
      ⟨497, 498, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_219 :
    b6r3a_02_odBoxOk 3
      ⟨498, 499, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_220 :
    b6r3a_02_odBoxOk 3
      ⟨499, 500, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_221 :
    b6r3a_02_odBoxOk 3
      ⟨500, 501, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_222 :
    b6r3a_02_odBoxOk 3
      ⟨501, 502, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_223 :
    b6r3a_02_odBoxOk 3
      ⟨502, 503, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_224 :
    b6r3a_02_odBoxOk 3
      ⟨503, 504, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_225 :
    b6r3a_02_odBoxOk 3
      ⟨504, 505, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_226 :
    b6r3a_02_odBoxOk 3
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_227 :
    b6r3a_02_odBoxOk 3
      ⟨506, 507, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_228 :
    b6r3a_02_odBoxOk 3
      ⟨507, 508, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_229 :
    b6r3a_02_odBoxOk 3
      ⟨508, 509, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_230 :
    b6r3a_02_odBoxOk 3
      ⟨509, 510, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_231 :
    b6r3a_02_odBoxOk 3
      ⟨510, 511, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_232 :
    b6r3a_02_odBoxOk 3
      ⟨511, 512, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_233 :
    b6r3a_02_odBoxOk 3
      ⟨512, 513, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_234 :
    b6r3a_02_odBoxOk 3
      ⟨513, 514, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_235 :
    b6r3a_02_odBoxOk 3
      ⟨514, 515, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_236 :
    b6r3a_02_odBoxOk 3
      ⟨515, 516, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_237 :
    b6r3a_02_odBoxOk 3
      ⟨516, 517, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_238 :
    b6r3a_02_odBoxOk 3
      ⟨517, 518, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_239 :
    b6r3a_02_odBoxOk 3
      ⟨518, 519, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_240 :
    b6r3a_02_odBoxOk 3
      ⟨519, 520, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_241 :
    b6r3a_02_odBoxOk 3
      ⟨520, 521, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_242 :
    b6r3a_02_odBoxOk 3
      ⟨521, 522, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_243 :
    b6r3a_02_odBoxOk 3
      ⟨522, 523, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_244 :
    b6r3a_02_odBoxOk 3
      ⟨523, 524, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_245 :
    b6r3a_02_odBoxOk 3
      ⟨1048, 1049, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_246 :
    b6r3a_02_odBoxOk 3
      ⟨1049, 1050, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_247 :
    b6r3a_02_odBoxOk 3
      ⟨1050, 1051, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_248 :
    b6r3a_02_odBoxOk 3
      ⟨1051, 1052, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_249 :
    b6r3a_02_odBoxOk 3
      ⟨1052, 1053, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_250 :
    b6r3a_02_odBoxOk 3
      ⟨1053, 1054, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_251 :
    b6r3a_02_odBoxOk 3
      ⟨1054, 1055, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_252 :
    b6r3a_02_odBoxOk 3
      ⟨1055, 1056, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_253 :
    b6r3a_02_odBoxOk 3
      ⟨1056, 1057, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_254 :
    b6r3a_02_odBoxOk 3
      ⟨1057, 1058, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_255 :
    b6r3a_02_odBoxOk 3
      ⟨1058, 1059, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_256 :
    b6r3a_02_odBoxOk 3
      ⟨1059, 1060, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_257 :
    b6r3a_02_odBoxOk 3
      ⟨1060, 1061, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_258 :
    b6r3a_02_odBoxOk 3
      ⟨1061, 1062, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_259 :
    b6r3a_02_odBoxOk 3
      ⟨1062, 1063, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_260 :
    b6r3a_02_odBoxOk 3
      ⟨1063, 1064, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_261 :
    b6r3a_02_odBoxOk 3
      ⟨1064, 1065, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_262 :
    b6r3a_02_odBoxOk 3
      ⟨1065, 1066, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_263 :
    b6r3a_02_odBoxOk 3
      ⟨1066, 1067, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_264 :
    b6r3a_02_odBoxOk 3
      ⟨1067, 1068, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_265 :
    b6r3a_02_odBoxOk 3
      ⟨1068, 1069, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_266 :
    b6r3a_02_odBoxOk 3
      ⟨1069, 1070, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_267 :
    b6r3a_02_odBoxOk 3
      ⟨1070, 1071, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_268 :
    b6r3a_02_odBoxOk 3
      ⟨1071, 1072, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_269 :
    b6r3a_02_odBoxOk 3
      ⟨1072, 1073, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_270 :
    b6r3a_02_odBoxOk 3
      ⟨1073, 1074, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_271 :
    b6r3a_02_odBoxOk 3
      ⟨1074, 1075, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_272 :
    b6r3a_02_odBoxOk 3
      ⟨1075, 1076, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_273 :
    b6r3a_02_odBoxOk 3
      ⟨1076, 1077, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_274 :
    b6r3a_02_odBoxOk 3
      ⟨1077, 1078, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_275 :
    b6r3a_02_odBoxOk 3
      ⟨1078, 1079, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_276 :
    b6r3a_02_odBoxOk 3
      ⟨1079, 1080, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_277 :
    b6r3a_02_odBoxOk 3
      ⟨1080, 1081, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_278 :
    b6r3a_02_odBoxOk 3
      ⟨1081, 1082, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_279 :
    b6r3a_02_odBoxOk 3
      ⟨1082, 1083, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_280 :
    b6r3a_02_odBoxOk 3
      ⟨1083, 1085, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_281 :
    b6r3a_02_odBoxOk 3
      ⟨1085, 1087, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_282 :
    b6r3a_02_odBoxOk 3
      ⟨1087, 1089, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_283 :
    b6r3a_02_odBoxOk 3
      ⟨1089, 1091, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_284 :
    b6r3a_02_odBoxOk 3
      ⟨1091, 1093, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_285 :
    b6r3a_02_odBoxOk 3
      ⟨1093, 1095, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_286 :
    b6r3a_02_odBoxOk 3
      ⟨1095, 1097, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_287 :
    b6r3a_02_odBoxOk 3
      ⟨1097, 1099, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_288 :
    b6r3a_02_odBoxOk 3
      ⟨1099, 1101, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_289 :
    b6r3a_02_odBoxOk 3
      ⟨1101, 1103, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_290 :
    b6r3a_02_odBoxOk 3
      ⟨1103, 1105, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_291 :
    b6r3a_02_odBoxOk 3
      ⟨1105, 1107, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_292 :
    b6r3a_02_odBoxOk 3
      ⟨1107, 1109, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_293 :
    b6r3a_02_odBoxOk 3
      ⟨1109, 1111, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_294 :
    b6r3a_02_odBoxOk 3
      ⟨1111, 1113, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_295 :
    b6r3a_02_odBoxOk 3
      ⟨1113, 1115, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_296 :
    b6r3a_02_odBoxOk 3
      ⟨1115, 1117, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_297 :
    b6r3a_02_odBoxOk 3
      ⟨1117, 1119, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_298 :
    b6r3a_02_odBoxOk 3
      ⟨1119, 1121, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_299 :
    b6r3a_02_odBoxOk 3
      ⟨1121, 1123, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_300 :
    b6r3a_02_odBoxOk 3
      ⟨1123, 1125, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_301 :
    b6r3a_02_odBoxOk 3
      ⟨1125, 1127, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_302 :
    b6r3a_02_odBoxOk 3
      ⟨1127, 1129, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_303 :
    b6r3a_02_odBoxOk 3
      ⟨1129, 1131, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_304 :
    b6r3a_02_odBoxOk 3
      ⟨1131, 1133, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_305 :
    b6r3a_02_odBoxOk 3
      ⟨1133, 1135, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_306 :
    b6r3a_02_odBoxOk 3
      ⟨1135, 1137, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_307 :
    b6r3a_02_odBoxOk 3
      ⟨1137, 1141, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_308 :
    b6r3a_02_odBoxOk 3
      ⟨1141, 1145, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_309 :
    b6r3a_02_odBoxOk 3
      ⟨1145, 1149, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_310 :
    b6r3a_02_odBoxOk 3
      ⟨1149, 1153, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_311 :
    b6r3a_02_odBoxOk 3
      ⟨1153, 1157, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_312 :
    b6r3a_02_odBoxOk 3
      ⟨1157, 1161, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_313 :
    b6r3a_02_odBoxOk 3
      ⟨1161, 1165, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_314 :
    b6r3a_02_odBoxOk 3
      ⟨1165, 1169, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_315 :
    b6r3a_02_odBoxOk 3
      ⟨1169, 1173, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_316 :
    b6r3a_02_odBoxOk 3
      ⟨1173, 1177, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_317 :
    b6r3a_02_odBoxOk 3
      ⟨1177, 1181, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_318 :
    b6r3a_02_odBoxOk 3
      ⟨1181, 1185, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_319 :
    b6r3a_02_odBoxOk 3
      ⟨1185, 1189, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_320 :
    b6r3a_02_odBoxOk 3
      ⟨1189, 1193, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_321 :
    b6r3a_02_odBoxOk 3
      ⟨1193, 1197, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_322 :
    b6r3a_02_odBoxOk 3
      ⟨1197, 1201, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_323 :
    b6r3a_02_odBoxOk 3
      ⟨1201, 1205, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_324 :
    b6r3a_02_odBoxOk 3
      ⟨1205, 1209, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_325 :
    b6r3a_02_odBoxOk 3
      ⟨1209, 1213, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_326 :
    b6r3a_02_odBoxOk 3
      ⟨1213, 1217, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_327 :
    b6r3a_02_odBoxOk 3
      ⟨1217, 1221, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_328 :
    b6r3a_02_odBoxOk 3
      ⟨1221, 1225, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_329 :
    b6r3a_02_odBoxOk 3
      ⟨1225, 1233, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_330 :
    b6r3a_02_odBoxOk 3
      ⟨1233, 1241, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_331 :
    b6r3a_02_odBoxOk 3
      ⟨1241, 1249, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_332 :
    b6r3a_02_odBoxOk 3
      ⟨1249, 1257, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_333 :
    b6r3a_02_odBoxOk 3
      ⟨1257, 1265, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_334 :
    b6r3a_02_odBoxOk 3
      ⟨1265, 1273, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_335 :
    b6r3a_02_odBoxOk 3
      ⟨1273, 1281, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_336 :
    b6r3a_02_odBoxOk 3
      ⟨1281, 1289, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_337 :
    b6r3a_02_odBoxOk 3
      ⟨1289, 1297, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_338 :
    b6r3a_02_odBoxOk 3
      ⟨1297, 1305, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_339 :
    b6r3a_02_odBoxOk 3
      ⟨1305, 1313, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_340 :
    b6r3a_02_odBoxOk 3
      ⟨1313, 1321, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_341 :
    b6r3a_02_odBoxOk 3
      ⟨1321, 1329, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_342 :
    b6r3a_02_odBoxOk 3
      ⟨1329, 1337, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_343 :
    b6r3a_02_odBoxOk 3
      ⟨1337, 1345, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_344 :
    b6r3a_02_odBoxOk 3
      ⟨1345, 1353, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_345 :
    b6r3a_02_odBoxOk 3
      ⟨1353, 1361, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_346 :
    b6r3a_02_odBoxOk 3
      ⟨1361, 1369, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_347 :
    b6r3a_02_odBoxOk 3
      ⟨1369, 1377, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_348 :
    b6r3a_02_odBoxOk 3
      ⟨1377, 1393, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_349 :
    b6r3a_02_odBoxOk 3
      ⟨1393, 1409, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_350 :
    b6r3a_02_odBoxOk 3
      ⟨1409, 1425, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_351 :
    b6r3a_02_odBoxOk 3
      ⟨1425, 1441, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_352 :
    b6r3a_02_odBoxOk 3
      ⟨1441, 1457, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_353 :
    b6r3a_02_odBoxOk 3
      ⟨1457, 1473, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_354 :
    b6r3a_02_odBoxOk 3
      ⟨1473, 1489, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_355 :
    b6r3a_02_odBoxOk 3
      ⟨1489, 1505, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_356 :
    b6r3a_02_odBoxOk 3
      ⟨1505, 1521, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_357 :
    b6r3a_02_odBoxOk 3
      ⟨1521, 1537, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_358 :
    b6r3a_02_odBoxOk 3
      ⟨1537, 1553, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_359 :
    b6r3a_02_odBoxOk 3
      ⟨1553, 1569, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_360 :
    b6r3a_02_odBoxOk 3
      ⟨1569, 1585, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_361 :
    b6r3a_02_odBoxOk 3
      ⟨1585, 1601, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_362 :
    b6r3a_02_odBoxOk 3
      ⟨1601, 1617, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_363 :
    b6r3a_02_odBoxOk 3
      ⟨1617, 1633, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_364 :
    b6r3a_02_odBoxOk 3
      ⟨1633, 1649, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_365 :
    b6r3a_02_odBoxOk 3
      ⟨1649, 1665, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_366 :
    b6r3a_02_odBoxOk 3
      ⟨1665, 1697, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_367 :
    b6r3a_02_odBoxOk 3
      ⟨1697, 1729, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_368 :
    b6r3a_02_odBoxOk 3
      ⟨1729, 1761, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_369 :
    b6r3a_02_odBoxOk 3
      ⟨1761, 1793, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_370 :
    b6r3a_02_odBoxOk 3
      ⟨1793, 1825, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_371 :
    b6r3a_02_odBoxOk 3
      ⟨1825, 1857, 128, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_372 :
    b6r3a_02_odBoxOk 3
      ⟨1857, 1889, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_373 :
    b6r3a_02_odBoxOk 3
      ⟨1889, 1921, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_374 :
    b6r3a_02_odBoxOk 3
      ⟨1921, 1953, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_375 :
    b6r3a_02_odBoxOk 3
      ⟨1953, 1985, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_376 :
    b6r3a_02_odBoxOk 3
      ⟨1985, 2017, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_377 :
    b6r3a_02_odBoxOk 3
      ⟨2017, 2049, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_378 :
    b6r3a_02_odBoxOk 3
      ⟨2049, 2081, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_379 :
    b6r3a_02_odBoxOk 3
      ⟨2081, 2113, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_380 :
    b6r3a_02_odBoxOk 3
      ⟨2113, 2145, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_381 :
    b6r3a_02_odBoxOk 3
      ⟨2145, 2177, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_382 :
    b6r3a_02_odBoxOk 3
      ⟨2177, 2209, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_383 :
    b6r3a_02_odBoxOk 3
      ⟨2209, 2273, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_384 :
    b6r3a_02_odBoxOk 3
      ⟨2273, 2337, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_385 :
    b6r3a_02_odBoxOk 3
      ⟨2337, 2401, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_386 :
    b6r3a_02_odBoxOk 3
      ⟨2401, 2465, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_387 :
    b6r3a_02_odBoxOk 3
      ⟨2465, 2529, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_388 :
    b6r3a_02_odBoxOk 3
      ⟨2529, 2593, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_389 :
    b6r3a_02_odBoxOk 3
      ⟨2593, 2657, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_390 :
    b6r3a_02_odBoxOk 3
      ⟨2657, 2721, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_391 :
    b6r3a_02_odBoxOk 3
      ⟨2721, 2785, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_392 :
    b6r3a_02_odBoxOk 3
      ⟨2785, 2849, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_393 :
    b6r3a_02_odBoxOk 3
      ⟨2849, 2913, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_394 :
    b6r3a_02_odBoxOk 3
      ⟨2913, 2977, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_395 :
    b6r3a_02_odBoxOk 3
      ⟨2977, 3041, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_396 :
    b6r3a_02_odBoxOk 3
      ⟨3041, 3105, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_397 :
    b6r3a_02_odBoxOk 3
      ⟨3105, 3169, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_398 :
    b6r3a_02_odBoxOk 3
      ⟨3169, 3233, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_399 :
    b6r3a_02_odBoxOk 3
      ⟨3233, 3297, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_400 :
    b6r3a_02_odBoxOk 3
      ⟨3297, 3425, 128, 23, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_401 :
    b6r3a_02_odBoxOk 3
      ⟨3425, 3553, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_402 :
    b6r3a_02_odBoxOk 3
      ⟨3553, 3681, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_403 :
    b6r3a_02_odBoxOk 3
      ⟨3681, 3809, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_404 :
    b6r3a_02_odBoxOk 3
      ⟨3809, 3937, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_405 :
    b6r3a_02_odBoxOk 3
      ⟨3937, 4065, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_406 :
    b6r3a_02_odBoxOk 3
      ⟨4065, 4193, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_407 :
    b6r3a_02_odBoxOk 3
      ⟨4193, 4321, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_408 :
    b6r3a_02_odBoxOk 3
      ⟨4321, 4449, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_409 :
    b6r3a_02_odBoxOk 3
      ⟨4449, 4577, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_410 :
    b6r3a_02_odBoxOk 3
      ⟨4577, 4705, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_411 :
    b6r3a_02_odBoxOk 3
      ⟨4705, 4833, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_412 :
    b6r3a_02_odBoxOk 3
      ⟨4833, 4961, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_413 :
    b6r3a_02_odBoxOk 3
      ⟨4961, 5089, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_414 :
    b6r3a_02_odBoxOk 3
      ⟨5089, 5217, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_415 :
    b6r3a_02_odBoxOk 3
      ⟨5217, 5345, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_416 :
    b6r3a_02_odBoxOk 3
      ⟨5345, 5473, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_417 :
    b6r3a_02_odBoxOk 3
      ⟨5473, 5601, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_418 :
    b6r3a_02_odBoxOk 3
      ⟨5601, 5857, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_419 :
    b6r3a_02_odBoxOk 3
      ⟨11714, 12001, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_420 :
    b6r3a_02_odBoxOk 3
      ⟨12001, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_02_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 3
      48 1
      607 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 3
      48 1
      4 1 (b6r3a_02_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_59 <|
  hr
private theorem b6r3a_02_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 3
      48 1
      199 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 3
      48 1
      607 128 (b6r3a_02_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_119 <|
  hr
private theorem b6r3a_02_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 3
      48 1
      459 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 3
      48 1
      199 32 (b6r3a_02_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_179 <|
  hr
private theorem b6r3a_02_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 3
      48 1
      519 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 3
      48 1
      459 64 (b6r3a_02_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_239 <|
  hr
private theorem b6r3a_02_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 3
      48 1
      1123 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 3
      48 1
      519 64 (b6r3a_02_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_299 <|
  hr
private theorem b6r3a_02_od3_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 3
      48 1
      1569 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 3
      48 1
      1123 128 (b6r3a_02_od3_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_359 <|
  hr
private theorem b6r3a_02_od3_ok_s6 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 3
      48 1
      12001 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 3
      48 1
      1569 128 (b6r3a_02_od3_boxes_c6 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_374 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_375 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_376 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_377 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_378 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_379 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_380 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_381 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_382 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_383 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_384 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_385 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_386 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_387 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_388 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_389 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_390 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_391 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_392 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_393 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_394 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_395 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_396 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_397 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_398 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_399 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_400 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_401 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_402 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_403 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_404 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_405 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_406 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_407 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_408 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_409 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_410 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_411 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_412 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_413 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_414 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_415 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_416 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_417 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_418 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_419 <|
  hr
private theorem b6r3a_02_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 3
      48 1
      12001 256 b6r3a_02_od3_boxes_c7 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_02_od3_420 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3a_02_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_02_pPos b6r3a_02_pNeg b6r3a_02_pPosCol b6r3a_02_pNegCol
      10340 10347 27970 27975 20000 3
      48 1
      4 1 b6r3a_02_od3_boxes = true :=
  b6r3a_02_od3_ok_s0 <|
  b6r3a_02_od3_ok_s1 <|
  b6r3a_02_od3_ok_s2 <|
  b6r3a_02_od3_ok_s3 <|
  b6r3a_02_od3_ok_s4 <|
  b6r3a_02_od3_ok_s5 <|
  b6r3a_02_od3_ok_s6 <|
  b6r3a_02_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
