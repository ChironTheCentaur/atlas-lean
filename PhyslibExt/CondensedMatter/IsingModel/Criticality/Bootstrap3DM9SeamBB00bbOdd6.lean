/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBB00bbCore

/-!
# Mixed Odd Chunk 6 for `[0.5165,0.517]x[1.373,1.3735]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9sbb_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sbb_00bb_od6_0 :
    m9sbb_00bb_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_1 :
    m9sbb_00bb_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_2 :
    m9sbb_00bb_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_3 :
    m9sbb_00bb_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_4 :
    m9sbb_00bb_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_5 :
    m9sbb_00bb_odBoxOk 6
      ⟨117, 118, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_6 :
    m9sbb_00bb_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_7 :
    m9sbb_00bb_odBoxOk 6
      ⟨237, 238, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_8 :
    m9sbb_00bb_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_9 :
    m9sbb_00bb_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_10 :
    m9sbb_00bb_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_11 :
    m9sbb_00bb_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_12 :
    m9sbb_00bb_odBoxOk 6
      ⟨484, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_13 :
    m9sbb_00bb_odBoxOk 6
      ⟨485, 486, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_14 :
    m9sbb_00bb_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_15 :
    m9sbb_00bb_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_16 :
    m9sbb_00bb_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_17 :
    m9sbb_00bb_odBoxOk 6
      ⟨489, 490, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_18 :
    m9sbb_00bb_odBoxOk 6
      ⟨490, 491, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_19 :
    m9sbb_00bb_odBoxOk 6
      ⟨982, 983, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_20 :
    m9sbb_00bb_odBoxOk 6
      ⟨983, 984, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_21 :
    m9sbb_00bb_odBoxOk 6
      ⟨984, 985, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_22 :
    m9sbb_00bb_odBoxOk 6
      ⟨985, 986, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_23 :
    m9sbb_00bb_odBoxOk 6
      ⟨986, 987, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_24 :
    m9sbb_00bb_odBoxOk 6
      ⟨987, 988, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_25 :
    m9sbb_00bb_odBoxOk 6
      ⟨988, 989, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_26 :
    m9sbb_00bb_odBoxOk 6
      ⟨989, 990, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_27 :
    m9sbb_00bb_odBoxOk 6
      ⟨990, 991, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_28 :
    m9sbb_00bb_odBoxOk 6
      ⟨991, 992, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_29 :
    m9sbb_00bb_odBoxOk 6
      ⟨496, 497, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_30 :
    m9sbb_00bb_odBoxOk 6
      ⟨497, 498, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_31 :
    m9sbb_00bb_odBoxOk 6
      ⟨498, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_32 :
    m9sbb_00bb_odBoxOk 6
      ⟨499, 500, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_33 :
    m9sbb_00bb_odBoxOk 6
      ⟨500, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_34 :
    m9sbb_00bb_odBoxOk 6
      ⟨501, 502, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_35 :
    m9sbb_00bb_odBoxOk 6
      ⟨251, 252, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_36 :
    m9sbb_00bb_odBoxOk 6
      ⟨252, 253, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_37 :
    m9sbb_00bb_odBoxOk 6
      ⟨253, 254, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_38 :
    m9sbb_00bb_odBoxOk 6
      ⟨254, 255, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_39 :
    m9sbb_00bb_odBoxOk 6
      ⟨255, 256, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_40 :
    m9sbb_00bb_odBoxOk 6
      ⟨256, 257, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_41 :
    m9sbb_00bb_odBoxOk 6
      ⟨257, 258, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_42 :
    m9sbb_00bb_odBoxOk 6
      ⟨258, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_43 :
    m9sbb_00bb_odBoxOk 6
      ⟨259, 261, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_44 :
    m9sbb_00bb_odBoxOk 6
      ⟨261, 263, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_45 :
    m9sbb_00bb_odBoxOk 6
      ⟨263, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_46 :
    m9sbb_00bb_odBoxOk 6
      ⟨265, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_47 :
    m9sbb_00bb_odBoxOk 6
      ⟨267, 269, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_48 :
    m9sbb_00bb_odBoxOk 6
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_49 :
    m9sbb_00bb_odBoxOk 6
      ⟨271, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_50 :
    m9sbb_00bb_odBoxOk 6
      ⟨273, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_51 :
    m9sbb_00bb_odBoxOk 6
      ⟨275, 277, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_52 :
    m9sbb_00bb_odBoxOk 6
      ⟨277, 279, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_53 :
    m9sbb_00bb_odBoxOk 6
      ⟨279, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_54 :
    m9sbb_00bb_odBoxOk 6
      ⟨281, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_55 :
    m9sbb_00bb_odBoxOk 6
      ⟨283, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_56 :
    m9sbb_00bb_odBoxOk 6
      ⟨285, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_57 :
    m9sbb_00bb_odBoxOk 6
      ⟨287, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_58 :
    m9sbb_00bb_odBoxOk 6
      ⟨289, 291, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_59 :
    m9sbb_00bb_odBoxOk 6
      ⟨291, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_60 :
    m9sbb_00bb_odBoxOk 6
      ⟨293, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_61 :
    m9sbb_00bb_odBoxOk 6
      ⟨295, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_62 :
    m9sbb_00bb_odBoxOk 6
      ⟨297, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_63 :
    m9sbb_00bb_odBoxOk 6
      ⟨299, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_64 :
    m9sbb_00bb_odBoxOk 6
      ⟨301, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_65 :
    m9sbb_00bb_odBoxOk 6
      ⟨303, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_66 :
    m9sbb_00bb_odBoxOk 6
      ⟨305, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_67 :
    m9sbb_00bb_odBoxOk 6
      ⟨307, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_68 :
    m9sbb_00bb_odBoxOk 6
      ⟨309, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_69 :
    m9sbb_00bb_odBoxOk 6
      ⟨311, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_70 :
    m9sbb_00bb_odBoxOk 6
      ⟨313, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_71 :
    m9sbb_00bb_odBoxOk 6
      ⟨315, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_72 :
    m9sbb_00bb_odBoxOk 6
      ⟨317, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_73 :
    m9sbb_00bb_odBoxOk 6
      ⟨319, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_74 :
    m9sbb_00bb_odBoxOk 6
      ⟨321, 323, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_75 :
    m9sbb_00bb_odBoxOk 6
      ⟨323, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_76 :
    m9sbb_00bb_odBoxOk 6
      ⟨325, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_77 :
    m9sbb_00bb_odBoxOk 6
      ⟨327, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_78 :
    m9sbb_00bb_odBoxOk 6
      ⟨329, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_79 :
    m9sbb_00bb_odBoxOk 6
      ⟨331, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_80 :
    m9sbb_00bb_odBoxOk 6
      ⟨333, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_81 :
    m9sbb_00bb_odBoxOk 6
      ⟨335, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_82 :
    m9sbb_00bb_odBoxOk 6
      ⟨337, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_83 :
    m9sbb_00bb_odBoxOk 6
      ⟨339, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_84 :
    m9sbb_00bb_odBoxOk 6
      ⟨341, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_85 :
    m9sbb_00bb_odBoxOk 6
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_86 :
    m9sbb_00bb_odBoxOk 6
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_87 :
    m9sbb_00bb_odBoxOk 6
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_88 :
    m9sbb_00bb_odBoxOk 6
      ⟨349, 351, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_89 :
    m9sbb_00bb_odBoxOk 6
      ⟨351, 353, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_90 :
    m9sbb_00bb_odBoxOk 6
      ⟨353, 355, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_91 :
    m9sbb_00bb_odBoxOk 6
      ⟨355, 357, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_92 :
    m9sbb_00bb_odBoxOk 6
      ⟨357, 359, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_93 :
    m9sbb_00bb_odBoxOk 6
      ⟨359, 361, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_94 :
    m9sbb_00bb_odBoxOk 6
      ⟨361, 363, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_95 :
    m9sbb_00bb_odBoxOk 6
      ⟨363, 364, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_96 :
    m9sbb_00bb_odBoxOk 6
      ⟨364, 365, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_97 :
    m9sbb_00bb_odBoxOk 6
      ⟨365, 366, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_98 :
    m9sbb_00bb_odBoxOk 6
      ⟨366, 367, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_99 :
    m9sbb_00bb_odBoxOk 6
      ⟨367, 368, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_100 :
    m9sbb_00bb_odBoxOk 6
      ⟨368, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_101 :
    m9sbb_00bb_odBoxOk 6
      ⟨369, 370, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_102 :
    m9sbb_00bb_odBoxOk 6
      ⟨370, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_103 :
    m9sbb_00bb_odBoxOk 6
      ⟨371, 372, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_104 :
    m9sbb_00bb_odBoxOk 6
      ⟨186, 187, 16, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_105 :
    m9sbb_00bb_odBoxOk 6
      ⟨187, 188, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_106 :
    m9sbb_00bb_odBoxOk 6
      ⟨188, 189, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_107 :
    m9sbb_00bb_odBoxOk 6
      ⟨189, 190, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_108 :
    m9sbb_00bb_odBoxOk 6
      ⟨190, 191, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_109 :
    m9sbb_00bb_odBoxOk 6
      ⟨191, 192, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_110 :
    m9sbb_00bb_odBoxOk 6
      ⟨192, 193, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_111 :
    m9sbb_00bb_odBoxOk 6
      ⟨193, 194, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_112 :
    m9sbb_00bb_odBoxOk 6
      ⟨194, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_113 :
    m9sbb_00bb_odBoxOk 6
      ⟨195, 196, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_114 :
    m9sbb_00bb_odBoxOk 6
      ⟨196, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_115 :
    m9sbb_00bb_odBoxOk 6
      ⟨197, 198, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_116 :
    m9sbb_00bb_odBoxOk 6
      ⟨198, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_117 :
    m9sbb_00bb_odBoxOk 6
      ⟨199, 200, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_118 :
    m9sbb_00bb_odBoxOk 6
      ⟨200, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_119 :
    m9sbb_00bb_odBoxOk 6
      ⟨201, 203, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_120 :
    m9sbb_00bb_odBoxOk 6
      ⟨203, 205, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_121 :
    m9sbb_00bb_odBoxOk 6
      ⟨205, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_122 :
    m9sbb_00bb_odBoxOk 6
      ⟨207, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_123 :
    m9sbb_00bb_odBoxOk 6
      ⟨209, 211, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_124 :
    m9sbb_00bb_odBoxOk 6
      ⟨211, 213, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_125 :
    m9sbb_00bb_odBoxOk 6
      ⟨213, 215, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_126 :
    m9sbb_00bb_odBoxOk 6
      ⟨215, 217, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_127 :
    m9sbb_00bb_odBoxOk 6
      ⟨217, 219, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_128 :
    m9sbb_00bb_odBoxOk 6
      ⟨219, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_129 :
    m9sbb_00bb_odBoxOk 6
      ⟨221, 223, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_130 :
    m9sbb_00bb_odBoxOk 6
      ⟨223, 225, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_131 :
    m9sbb_00bb_odBoxOk 6
      ⟨225, 227, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_132 :
    m9sbb_00bb_odBoxOk 6
      ⟨227, 229, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_133 :
    m9sbb_00bb_odBoxOk 6
      ⟨229, 233, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_134 :
    m9sbb_00bb_odBoxOk 6
      ⟨233, 237, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_135 :
    m9sbb_00bb_odBoxOk 6
      ⟨237, 241, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_136 :
    m9sbb_00bb_odBoxOk 6
      ⟨241, 245, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_137 :
    m9sbb_00bb_odBoxOk 6
      ⟨245, 249, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_138 :
    m9sbb_00bb_odBoxOk 6
      ⟨249, 253, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_139 :
    m9sbb_00bb_odBoxOk 6
      ⟨253, 257, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_140 :
    m9sbb_00bb_odBoxOk 6
      ⟨257, 261, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_141 :
    m9sbb_00bb_odBoxOk 6
      ⟨261, 265, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_142 :
    m9sbb_00bb_odBoxOk 6
      ⟨265, 269, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_143 :
    m9sbb_00bb_odBoxOk 6
      ⟨269, 273, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_144 :
    m9sbb_00bb_odBoxOk 6
      ⟨273, 277, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_145 :
    m9sbb_00bb_odBoxOk 6
      ⟨277, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_146 :
    m9sbb_00bb_odBoxOk 6
      ⟨281, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_147 :
    m9sbb_00bb_odBoxOk 6
      ⟨285, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_148 :
    m9sbb_00bb_odBoxOk 6
      ⟨289, 297, 16, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_149 :
    m9sbb_00bb_odBoxOk 6
      ⟨297, 305, 16, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_150 :
    m9sbb_00bb_odBoxOk 6
      ⟨305, 313, 16, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_151 :
    m9sbb_00bb_odBoxOk 6
      ⟨313, 321, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_152 :
    m9sbb_00bb_odBoxOk 6
      ⟨321, 329, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_153 :
    m9sbb_00bb_odBoxOk 6
      ⟨329, 337, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_154 :
    m9sbb_00bb_odBoxOk 6
      ⟨337, 345, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_155 :
    m9sbb_00bb_odBoxOk 6
      ⟨345, 353, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_156 :
    m9sbb_00bb_odBoxOk 6
      ⟨353, 361, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_157 :
    m9sbb_00bb_odBoxOk 6
      ⟨361, 369, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_158 :
    m9sbb_00bb_odBoxOk 6
      ⟨369, 377, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_159 :
    m9sbb_00bb_odBoxOk 6
      ⟨377, 385, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_160 :
    m9sbb_00bb_odBoxOk 6
      ⟨385, 393, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_161 :
    m9sbb_00bb_odBoxOk 6
      ⟨393, 401, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_162 :
    m9sbb_00bb_odBoxOk 6
      ⟨401, 409, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_163 :
    m9sbb_00bb_odBoxOk 6
      ⟨409, 417, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_164 :
    m9sbb_00bb_odBoxOk 6
      ⟨417, 425, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_165 :
    m9sbb_00bb_odBoxOk 6
      ⟨425, 441, 16, 22, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_166 :
    m9sbb_00bb_odBoxOk 6
      ⟨441, 457, 16, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_167 :
    m9sbb_00bb_odBoxOk 6
      ⟨457, 473, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_168 :
    m9sbb_00bb_odBoxOk 6
      ⟨473, 489, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_169 :
    m9sbb_00bb_odBoxOk 6
      ⟨489, 505, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_170 :
    m9sbb_00bb_odBoxOk 6
      ⟨505, 521, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_171 :
    m9sbb_00bb_odBoxOk 6
      ⟨521, 537, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_172 :
    m9sbb_00bb_odBoxOk 6
      ⟨537, 553, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_173 :
    m9sbb_00bb_odBoxOk 6
      ⟨553, 569, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_174 :
    m9sbb_00bb_odBoxOk 6
      ⟨569, 585, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_175 :
    m9sbb_00bb_odBoxOk 6
      ⟨585, 601, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_176 :
    m9sbb_00bb_odBoxOk 6
      ⟨601, 617, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_177 :
    m9sbb_00bb_odBoxOk 6
      ⟨617, 633, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_178 :
    m9sbb_00bb_odBoxOk 6
      ⟨633, 649, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_179 :
    m9sbb_00bb_odBoxOk 6
      ⟨649, 665, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_180 :
    m9sbb_00bb_odBoxOk 6
      ⟨665, 681, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_181 :
    m9sbb_00bb_odBoxOk 6
      ⟨681, 697, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_182 :
    m9sbb_00bb_odBoxOk 6
      ⟨697, 729, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_183 :
    m9sbb_00bb_odBoxOk 6
      ⟨1458, 1497, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_184 :
    m9sbb_00bb_odBoxOk 6
      ⟨1497, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 6
      48 1
      293 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 6
      48 1
      7 1 (m9sbb_00bb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_59 <|
  hr
private theorem m9sbb_00bb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 6
      48 1
      203 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 6
      48 1
      293 32 (m9sbb_00bb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_119 <|
  hr
private theorem m9sbb_00bb_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 6
      48 1
      665 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 6
      48 1
      203 16 (m9sbb_00bb_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_179 <|
  hr
private theorem m9sbb_00bb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 6
      48 1
      665 16 m9sbb_00bb_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od6_184 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sbb_00bb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 6
      48 1
      7 1 m9sbb_00bb_od6_boxes = true :=
  m9sbb_00bb_od6_ok_s0 <|
  m9sbb_00bb_od6_ok_s1 <|
  m9sbb_00bb_od6_ok_s2 <|
  m9sbb_00bb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
