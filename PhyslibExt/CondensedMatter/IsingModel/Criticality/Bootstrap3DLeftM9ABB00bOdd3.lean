/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB00bCore

/-!
# Mixed Odd Chunk 3 for `[0.5155,0.516]x[1.37875,1.380313]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9abb_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_00b_od3_0 :
    m9abb_00b_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_1 :
    m9abb_00b_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_2 :
    m9abb_00b_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_3 :
    m9abb_00b_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_4 :
    m9abb_00b_odBoxOk 3
      ⟨263, 265, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_5 :
    m9abb_00b_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_6 :
    m9abb_00b_odBoxOk 3
      ⟨267, 269, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_7 :
    m9abb_00b_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_8 :
    m9abb_00b_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_9 :
    m9abb_00b_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_10 :
    m9abb_00b_odBoxOk 3
      ⟨275, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_11 :
    m9abb_00b_odBoxOk 3
      ⟨277, 279, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_12 :
    m9abb_00b_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_13 :
    m9abb_00b_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_14 :
    m9abb_00b_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_15 :
    m9abb_00b_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_16 :
    m9abb_00b_odBoxOk 3
      ⟨283, 284, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_17 :
    m9abb_00b_odBoxOk 3
      ⟨284, 285, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_18 :
    m9abb_00b_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_19 :
    m9abb_00b_odBoxOk 3
      ⟨286, 287, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_20 :
    m9abb_00b_odBoxOk 3
      ⟨287, 288, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_21 :
    m9abb_00b_odBoxOk 3
      ⟨576, 577, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_22 :
    m9abb_00b_odBoxOk 3
      ⟨577, 578, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_23 :
    m9abb_00b_odBoxOk 3
      ⟨578, 579, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_24 :
    m9abb_00b_odBoxOk 3
      ⟨1158, 1159, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_25 :
    m9abb_00b_odBoxOk 3
      ⟨1159, 1160, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_26 :
    m9abb_00b_odBoxOk 3
      ⟨1160, 1161, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_27 :
    m9abb_00b_odBoxOk 3
      ⟨1161, 1162, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_28 :
    m9abb_00b_odBoxOk 3
      ⟨1162, 1163, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_29 :
    m9abb_00b_odBoxOk 3
      ⟨1163, 1164, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_30 :
    m9abb_00b_odBoxOk 3
      ⟨1164, 1165, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_31 :
    m9abb_00b_odBoxOk 3
      ⟨1165, 1166, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_32 :
    m9abb_00b_odBoxOk 3
      ⟨1166, 1167, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_33 :
    m9abb_00b_odBoxOk 3
      ⟨1167, 1168, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_34 :
    m9abb_00b_odBoxOk 3
      ⟨1168, 1169, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_35 :
    m9abb_00b_odBoxOk 3
      ⟨1169, 1170, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_36 :
    m9abb_00b_odBoxOk 3
      ⟨1170, 1171, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_37 :
    m9abb_00b_odBoxOk 3
      ⟨1171, 1172, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_38 :
    m9abb_00b_odBoxOk 3
      ⟨1172, 1173, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_39 :
    m9abb_00b_odBoxOk 3
      ⟨1173, 1174, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_40 :
    m9abb_00b_odBoxOk 3
      ⟨1174, 1175, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_41 :
    m9abb_00b_odBoxOk 3
      ⟨1175, 1176, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_42 :
    m9abb_00b_odBoxOk 3
      ⟨1176, 1177, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_43 :
    m9abb_00b_odBoxOk 3
      ⟨1177, 1178, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_44 :
    m9abb_00b_odBoxOk 3
      ⟨1178, 1179, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_45 :
    m9abb_00b_odBoxOk 3
      ⟨1179, 1180, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_46 :
    m9abb_00b_odBoxOk 3
      ⟨1180, 1181, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_47 :
    m9abb_00b_odBoxOk 3
      ⟨1181, 1182, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_48 :
    m9abb_00b_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_49 :
    m9abb_00b_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_50 :
    m9abb_00b_odBoxOk 3
      ⟨592, 593, 128, 44, 20, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_51 :
    m9abb_00b_odBoxOk 3
      ⟨593, 594, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_52 :
    m9abb_00b_odBoxOk 3
      ⟨594, 595, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_53 :
    m9abb_00b_odBoxOk 3
      ⟨595, 596, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_54 :
    m9abb_00b_odBoxOk 3
      ⟨596, 597, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_55 :
    m9abb_00b_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_56 :
    m9abb_00b_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_57 :
    m9abb_00b_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_58 :
    m9abb_00b_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_59 :
    m9abb_00b_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_60 :
    m9abb_00b_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_61 :
    m9abb_00b_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_62 :
    m9abb_00b_odBoxOk 3
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_63 :
    m9abb_00b_odBoxOk 3
      ⟨605, 606, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_64 :
    m9abb_00b_odBoxOk 3
      ⟨303, 304, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_65 :
    m9abb_00b_odBoxOk 3
      ⟨304, 305, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_66 :
    m9abb_00b_odBoxOk 3
      ⟨305, 306, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_67 :
    m9abb_00b_odBoxOk 3
      ⟨306, 307, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_68 :
    m9abb_00b_odBoxOk 3
      ⟨307, 308, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_69 :
    m9abb_00b_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_70 :
    m9abb_00b_odBoxOk 3
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_71 :
    m9abb_00b_odBoxOk 3
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_72 :
    m9abb_00b_odBoxOk 3
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_73 :
    m9abb_00b_odBoxOk 3
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_74 :
    m9abb_00b_odBoxOk 3
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_75 :
    m9abb_00b_odBoxOk 3
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_76 :
    m9abb_00b_odBoxOk 3
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_77 :
    m9abb_00b_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_78 :
    m9abb_00b_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_79 :
    m9abb_00b_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_80 :
    m9abb_00b_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_81 :
    m9abb_00b_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_82 :
    m9abb_00b_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_83 :
    m9abb_00b_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_84 :
    m9abb_00b_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_85 :
    m9abb_00b_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_86 :
    m9abb_00b_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_87 :
    m9abb_00b_odBoxOk 3
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_88 :
    m9abb_00b_odBoxOk 3
      ⟨327, 328, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_89 :
    m9abb_00b_odBoxOk 3
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_90 :
    m9abb_00b_odBoxOk 3
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_91 :
    m9abb_00b_odBoxOk 3
      ⟨330, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_92 :
    m9abb_00b_odBoxOk 3
      ⟨331, 332, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_93 :
    m9abb_00b_odBoxOk 3
      ⟨332, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_94 :
    m9abb_00b_odBoxOk 3
      ⟨333, 334, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_95 :
    m9abb_00b_odBoxOk 3
      ⟨334, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_96 :
    m9abb_00b_odBoxOk 3
      ⟨335, 336, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_97 :
    m9abb_00b_odBoxOk 3
      ⟨336, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_98 :
    m9abb_00b_odBoxOk 3
      ⟨337, 338, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_99 :
    m9abb_00b_odBoxOk 3
      ⟨338, 339, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_100 :
    m9abb_00b_odBoxOk 3
      ⟨339, 340, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_101 :
    m9abb_00b_odBoxOk 3
      ⟨340, 341, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_102 :
    m9abb_00b_odBoxOk 3
      ⟨341, 342, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_103 :
    m9abb_00b_odBoxOk 3
      ⟨342, 343, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_104 :
    m9abb_00b_odBoxOk 3
      ⟨343, 344, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_105 :
    m9abb_00b_odBoxOk 3
      ⟨344, 345, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_106 :
    m9abb_00b_odBoxOk 3
      ⟨345, 346, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_107 :
    m9abb_00b_odBoxOk 3
      ⟨346, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_108 :
    m9abb_00b_odBoxOk 3
      ⟨347, 348, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_109 :
    m9abb_00b_odBoxOk 3
      ⟨348, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_110 :
    m9abb_00b_odBoxOk 3
      ⟨349, 350, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_111 :
    m9abb_00b_odBoxOk 3
      ⟨350, 351, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_112 :
    m9abb_00b_odBoxOk 3
      ⟨351, 352, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_113 :
    m9abb_00b_odBoxOk 3
      ⟨352, 353, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_114 :
    m9abb_00b_odBoxOk 3
      ⟨353, 354, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_115 :
    m9abb_00b_odBoxOk 3
      ⟨177, 178, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_116 :
    m9abb_00b_odBoxOk 3
      ⟨178, 179, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_117 :
    m9abb_00b_odBoxOk 3
      ⟨179, 180, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_118 :
    m9abb_00b_odBoxOk 3
      ⟨180, 181, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_119 :
    m9abb_00b_odBoxOk 3
      ⟨181, 182, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_120 :
    m9abb_00b_odBoxOk 3
      ⟨182, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_121 :
    m9abb_00b_odBoxOk 3
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_122 :
    m9abb_00b_odBoxOk 3
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_123 :
    m9abb_00b_odBoxOk 3
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_124 :
    m9abb_00b_odBoxOk 3
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_125 :
    m9abb_00b_odBoxOk 3
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_126 :
    m9abb_00b_odBoxOk 3
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_127 :
    m9abb_00b_odBoxOk 3
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_128 :
    m9abb_00b_odBoxOk 3
      ⟨95, 96, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_129 :
    m9abb_00b_odBoxOk 3
      ⟨96, 97, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_130 :
    m9abb_00b_odBoxOk 3
      ⟨97, 98, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_131 :
    m9abb_00b_odBoxOk 3
      ⟨98, 99, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_132 :
    m9abb_00b_odBoxOk 3
      ⟨99, 100, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_133 :
    m9abb_00b_odBoxOk 3
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_134 :
    m9abb_00b_odBoxOk 3
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_135 :
    m9abb_00b_odBoxOk 3
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_136 :
    m9abb_00b_odBoxOk 3
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_137 :
    m9abb_00b_odBoxOk 3
      ⟨104, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_138 :
    m9abb_00b_odBoxOk 3
      ⟨105, 106, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_139 :
    m9abb_00b_odBoxOk 3
      ⟨106, 107, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_140 :
    m9abb_00b_odBoxOk 3
      ⟨107, 108, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_141 :
    m9abb_00b_odBoxOk 3
      ⟨54, 55, 8, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_142 :
    m9abb_00b_odBoxOk 3
      ⟨55, 56, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_143 :
    m9abb_00b_odBoxOk 3
      ⟨56, 57, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_144 :
    m9abb_00b_odBoxOk 3
      ⟨57, 58, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_145 :
    m9abb_00b_odBoxOk 3
      ⟨58, 59, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_146 :
    m9abb_00b_odBoxOk 3
      ⟨59, 60, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_147 :
    m9abb_00b_odBoxOk 3
      ⟨60, 61, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_148 :
    m9abb_00b_odBoxOk 3
      ⟨61, 62, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_149 :
    m9abb_00b_odBoxOk 3
      ⟨62, 63, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_150 :
    m9abb_00b_odBoxOk 3
      ⟨63, 64, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_151 :
    m9abb_00b_odBoxOk 3
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_152 :
    m9abb_00b_odBoxOk 3
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_153 :
    m9abb_00b_odBoxOk 3
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_154 :
    m9abb_00b_odBoxOk 3
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_155 :
    m9abb_00b_odBoxOk 3
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_156 :
    m9abb_00b_odBoxOk 3
      ⟨69, 70, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_157 :
    m9abb_00b_odBoxOk 3
      ⟨70, 71, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_158 :
    m9abb_00b_odBoxOk 3
      ⟨71, 72, 8, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_159 :
    m9abb_00b_odBoxOk 3
      ⟨72, 73, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_160 :
    m9abb_00b_odBoxOk 3
      ⟨73, 74, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_161 :
    m9abb_00b_odBoxOk 3
      ⟨37, 38, 4, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_162 :
    m9abb_00b_odBoxOk 3
      ⟨38, 39, 4, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_163 :
    m9abb_00b_odBoxOk 3
      ⟨39, 40, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_164 :
    m9abb_00b_odBoxOk 3
      ⟨40, 41, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_165 :
    m9abb_00b_odBoxOk 3
      ⟨41, 42, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_166 :
    m9abb_00b_odBoxOk 3
      ⟨42, 43, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_167 :
    m9abb_00b_odBoxOk 3
      ⟨43, 44, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_168 :
    m9abb_00b_odBoxOk 3
      ⟨44, 45, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_169 :
    m9abb_00b_odBoxOk 3
      ⟨45, 46, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_170 :
    m9abb_00b_odBoxOk 3
      ⟨46, 47, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_171 :
    m9abb_00b_odBoxOk 3
      ⟨47, 48, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_172 :
    m9abb_00b_odBoxOk 3
      ⟨48, 49, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_173 :
    m9abb_00b_odBoxOk 3
      ⟨49, 50, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_174 :
    m9abb_00b_odBoxOk 3
      ⟨50, 51, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_175 :
    m9abb_00b_odBoxOk 3
      ⟨51, 52, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_176 :
    m9abb_00b_odBoxOk 3
      ⟨52, 53, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_177 :
    m9abb_00b_odBoxOk 3
      ⟨53, 54, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_178 :
    m9abb_00b_odBoxOk 3
      ⟨54, 55, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_179 :
    m9abb_00b_odBoxOk 3
      ⟨55, 56, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_180 :
    m9abb_00b_odBoxOk 3
      ⟨56, 57, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_181 :
    m9abb_00b_odBoxOk 3
      ⟨57, 58, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_182 :
    m9abb_00b_odBoxOk 3
      ⟨58, 59, 4, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_183 :
    m9abb_00b_odBoxOk 3
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_184 :
    m9abb_00b_odBoxOk 3
      ⟨60, 61, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_185 :
    m9abb_00b_odBoxOk 3
      ⟨61, 62, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_186 :
    m9abb_00b_odBoxOk 3
      ⟨31, 32, 2, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_187 :
    m9abb_00b_odBoxOk 3
      ⟨32, 33, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_188 :
    m9abb_00b_odBoxOk 3
      ⟨33, 34, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_189 :
    m9abb_00b_odBoxOk 3
      ⟨34, 35, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_190 :
    m9abb_00b_odBoxOk 3
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_191 :
    m9abb_00b_odBoxOk 3
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_192 :
    m9abb_00b_odBoxOk 3
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_193 :
    m9abb_00b_odBoxOk 3
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_194 :
    m9abb_00b_odBoxOk 3
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_195 :
    m9abb_00b_odBoxOk 3
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_196 :
    m9abb_00b_odBoxOk 3
      ⟨41, 42, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_197 :
    m9abb_00b_odBoxOk 3
      ⟨42, 43, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_198 :
    m9abb_00b_odBoxOk 3
      ⟨43, 44, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_199 :
    m9abb_00b_odBoxOk 3
      ⟨44, 45, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_200 :
    m9abb_00b_odBoxOk 3
      ⟨45, 47, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_201 :
    m9abb_00b_odBoxOk 3
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_202 :
    m9abb_00b_odBoxOk 3
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_203 :
    m9abb_00b_odBoxOk 3
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_204 :
    m9abb_00b_odBoxOk 3
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_205 :
    m9abb_00b_odBoxOk 3
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_206 :
    m9abb_00b_odBoxOk 3
      ⟨57, 59, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_207 :
    m9abb_00b_odBoxOk 3
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_208 :
    m9abb_00b_odBoxOk 3
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_209 :
    m9abb_00b_odBoxOk 3
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_210 :
    m9abb_00b_odBoxOk 3
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_211 :
    m9abb_00b_odBoxOk 3
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_212 :
    m9abb_00b_odBoxOk 3
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_213 :
    m9abb_00b_odBoxOk 3
      ⟨71, 75, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_214 :
    m9abb_00b_odBoxOk 3
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_215 :
    m9abb_00b_odBoxOk 3
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_216 :
    m9abb_00b_odBoxOk 3
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_217 :
    m9abb_00b_odBoxOk 3
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_218 :
    m9abb_00b_odBoxOk 3
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_00b_pPos m9abb_00b_pNeg m9abb_00b_pPosCol m9abb_00b_pNegCol
      8248 8256 22060 22085 16000 3
      48 1
      602 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_00b_pPos m9abb_00b_pNeg m9abb_00b_pPosCol m9abb_00b_pNegCol
      8248 8256 22060 22085 16000 3
      48 1
      4 1 (m9abb_00b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_59 <|
  hr
private theorem m9abb_00b_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_00b_pPos m9abb_00b_pNeg m9abb_00b_pPosCol m9abb_00b_pNegCol
      8248 8256 22060 22085 16000 3
      48 1
      182 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_00b_pPos m9abb_00b_pNeg m9abb_00b_pPosCol m9abb_00b_pNegCol
      8248 8256 22060 22085 16000 3
      48 1
      602 128 (m9abb_00b_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_119 <|
  hr
private theorem m9abb_00b_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_00b_pPos m9abb_00b_pNeg m9abb_00b_pPosCol m9abb_00b_pNegCol
      8248 8256 22060 22085 16000 3
      48 1
      56 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_00b_pPos m9abb_00b_pNeg m9abb_00b_pPosCol m9abb_00b_pNegCol
      8248 8256 22060 22085 16000 3
      48 1
      182 32 (m9abb_00b_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_179 <|
  hr
private theorem m9abb_00b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_00b_pPos m9abb_00b_pNeg m9abb_00b_pPosCol m9abb_00b_pNegCol
      8248 8256 22060 22085 16000 3
      48 1
      56 4 m9abb_00b_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od3_218 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_00b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_00b_pPos m9abb_00b_pNeg m9abb_00b_pPosCol m9abb_00b_pNegCol
      8248 8256 22060 22085 16000 3
      48 1
      4 1 m9abb_00b_od3_boxes = true :=
  m9abb_00b_od3_ok_s0 <|
  m9abb_00b_od3_ok_s1 <|
  m9abb_00b_od3_ok_s2 <|
  m9abb_00b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
