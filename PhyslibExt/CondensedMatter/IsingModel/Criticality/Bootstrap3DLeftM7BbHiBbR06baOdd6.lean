/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiBbR06baCore

/-!
# Mixed Odd Chunk 6 for `[0.514625,0.515]x[1.377188,1.377891]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7hbbr_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hbbr_06ba_od6_0 :
    m7hbbr_06ba_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_1 :
    m7hbbr_06ba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_2 :
    m7hbbr_06ba_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_3 :
    m7hbbr_06ba_odBoxOk 6
      ⟨115, 116, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_4 :
    m7hbbr_06ba_odBoxOk 6
      ⟨232, 233, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_5 :
    m7hbbr_06ba_odBoxOk 6
      ⟨233, 234, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_6 :
    m7hbbr_06ba_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_7 :
    m7hbbr_06ba_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_8 :
    m7hbbr_06ba_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_9 :
    m7hbbr_06ba_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_10 :
    m7hbbr_06ba_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_11 :
    m7hbbr_06ba_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_12 :
    m7hbbr_06ba_odBoxOk 6
      ⟨480, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_13 :
    m7hbbr_06ba_odBoxOk 6
      ⟨481, 482, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_14 :
    m7hbbr_06ba_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_15 :
    m7hbbr_06ba_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_16 :
    m7hbbr_06ba_odBoxOk 6
      ⟨484, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_17 :
    m7hbbr_06ba_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_18 :
    m7hbbr_06ba_odBoxOk 6
      ⟨486, 487, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_19 :
    m7hbbr_06ba_odBoxOk 6
      ⟨487, 488, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_20 :
    m7hbbr_06ba_odBoxOk 6
      ⟨488, 489, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_21 :
    m7hbbr_06ba_odBoxOk 6
      ⟨489, 490, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_22 :
    m7hbbr_06ba_odBoxOk 6
      ⟨980, 981, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_23 :
    m7hbbr_06ba_odBoxOk 6
      ⟨981, 982, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_24 :
    m7hbbr_06ba_odBoxOk 6
      ⟨982, 983, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_25 :
    m7hbbr_06ba_odBoxOk 6
      ⟨983, 984, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_26 :
    m7hbbr_06ba_odBoxOk 6
      ⟨984, 985, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_27 :
    m7hbbr_06ba_odBoxOk 6
      ⟨985, 986, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_28 :
    m7hbbr_06ba_odBoxOk 6
      ⟨986, 987, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_29 :
    m7hbbr_06ba_odBoxOk 6
      ⟨987, 988, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_30 :
    m7hbbr_06ba_odBoxOk 6
      ⟨988, 989, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_31 :
    m7hbbr_06ba_odBoxOk 6
      ⟨989, 990, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_32 :
    m7hbbr_06ba_odBoxOk 6
      ⟨990, 991, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_33 :
    m7hbbr_06ba_odBoxOk 6
      ⟨991, 992, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_34 :
    m7hbbr_06ba_odBoxOk 6
      ⟨992, 993, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_35 :
    m7hbbr_06ba_odBoxOk 6
      ⟨993, 994, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_36 :
    m7hbbr_06ba_odBoxOk 6
      ⟨994, 995, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_37 :
    m7hbbr_06ba_odBoxOk 6
      ⟨995, 996, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_38 :
    m7hbbr_06ba_odBoxOk 6
      ⟨498, 499, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_39 :
    m7hbbr_06ba_odBoxOk 6
      ⟨499, 500, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_40 :
    m7hbbr_06ba_odBoxOk 6
      ⟨500, 501, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_41 :
    m7hbbr_06ba_odBoxOk 6
      ⟨501, 502, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_42 :
    m7hbbr_06ba_odBoxOk 6
      ⟨502, 503, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_43 :
    m7hbbr_06ba_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_44 :
    m7hbbr_06ba_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_45 :
    m7hbbr_06ba_odBoxOk 6
      ⟨505, 506, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_46 :
    m7hbbr_06ba_odBoxOk 6
      ⟨506, 507, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_47 :
    m7hbbr_06ba_odBoxOk 6
      ⟨507, 508, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_48 :
    m7hbbr_06ba_odBoxOk 6
      ⟨508, 509, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_49 :
    m7hbbr_06ba_odBoxOk 6
      ⟨509, 510, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_50 :
    m7hbbr_06ba_odBoxOk 6
      ⟨510, 511, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_51 :
    m7hbbr_06ba_odBoxOk 6
      ⟨511, 512, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_52 :
    m7hbbr_06ba_odBoxOk 6
      ⟨512, 513, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_53 :
    m7hbbr_06ba_odBoxOk 6
      ⟨513, 514, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_54 :
    m7hbbr_06ba_odBoxOk 6
      ⟨257, 258, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_55 :
    m7hbbr_06ba_odBoxOk 6
      ⟨258, 259, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_56 :
    m7hbbr_06ba_odBoxOk 6
      ⟨259, 260, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_57 :
    m7hbbr_06ba_odBoxOk 6
      ⟨260, 261, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_58 :
    m7hbbr_06ba_odBoxOk 6
      ⟨261, 262, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_59 :
    m7hbbr_06ba_odBoxOk 6
      ⟨262, 263, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_60 :
    m7hbbr_06ba_odBoxOk 6
      ⟨263, 264, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_61 :
    m7hbbr_06ba_odBoxOk 6
      ⟨264, 265, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_62 :
    m7hbbr_06ba_odBoxOk 6
      ⟨265, 266, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_63 :
    m7hbbr_06ba_odBoxOk 6
      ⟨266, 267, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_64 :
    m7hbbr_06ba_odBoxOk 6
      ⟨267, 268, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_65 :
    m7hbbr_06ba_odBoxOk 6
      ⟨268, 269, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_66 :
    m7hbbr_06ba_odBoxOk 6
      ⟨269, 270, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_67 :
    m7hbbr_06ba_odBoxOk 6
      ⟨270, 271, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_68 :
    m7hbbr_06ba_odBoxOk 6
      ⟨271, 272, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_69 :
    m7hbbr_06ba_odBoxOk 6
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_70 :
    m7hbbr_06ba_odBoxOk 6
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_71 :
    m7hbbr_06ba_odBoxOk 6
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_72 :
    m7hbbr_06ba_odBoxOk 6
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_73 :
    m7hbbr_06ba_odBoxOk 6
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_74 :
    m7hbbr_06ba_odBoxOk 6
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_75 :
    m7hbbr_06ba_odBoxOk 6
      ⟨278, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_76 :
    m7hbbr_06ba_odBoxOk 6
      ⟨279, 280, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_77 :
    m7hbbr_06ba_odBoxOk 6
      ⟨280, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_78 :
    m7hbbr_06ba_odBoxOk 6
      ⟨281, 282, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_79 :
    m7hbbr_06ba_odBoxOk 6
      ⟨282, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_80 :
    m7hbbr_06ba_odBoxOk 6
      ⟨283, 284, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_81 :
    m7hbbr_06ba_odBoxOk 6
      ⟨284, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_82 :
    m7hbbr_06ba_odBoxOk 6
      ⟨285, 286, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_83 :
    m7hbbr_06ba_odBoxOk 6
      ⟨286, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_84 :
    m7hbbr_06ba_odBoxOk 6
      ⟨287, 288, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_85 :
    m7hbbr_06ba_odBoxOk 6
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_86 :
    m7hbbr_06ba_odBoxOk 6
      ⟨289, 290, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_87 :
    m7hbbr_06ba_odBoxOk 6
      ⟨290, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_88 :
    m7hbbr_06ba_odBoxOk 6
      ⟨291, 292, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_89 :
    m7hbbr_06ba_odBoxOk 6
      ⟨292, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_90 :
    m7hbbr_06ba_odBoxOk 6
      ⟨293, 294, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_91 :
    m7hbbr_06ba_odBoxOk 6
      ⟨294, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_92 :
    m7hbbr_06ba_odBoxOk 6
      ⟨295, 296, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_93 :
    m7hbbr_06ba_odBoxOk 6
      ⟨296, 297, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_94 :
    m7hbbr_06ba_odBoxOk 6
      ⟨297, 298, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_95 :
    m7hbbr_06ba_odBoxOk 6
      ⟨298, 299, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_96 :
    m7hbbr_06ba_odBoxOk 6
      ⟨299, 300, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_97 :
    m7hbbr_06ba_odBoxOk 6
      ⟨300, 301, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_98 :
    m7hbbr_06ba_odBoxOk 6
      ⟨301, 302, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_99 :
    m7hbbr_06ba_odBoxOk 6
      ⟨302, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_100 :
    m7hbbr_06ba_odBoxOk 6
      ⟨303, 304, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_101 :
    m7hbbr_06ba_odBoxOk 6
      ⟨304, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_102 :
    m7hbbr_06ba_odBoxOk 6
      ⟨305, 307, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_103 :
    m7hbbr_06ba_odBoxOk 6
      ⟨307, 309, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_104 :
    m7hbbr_06ba_odBoxOk 6
      ⟨309, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_105 :
    m7hbbr_06ba_odBoxOk 6
      ⟨311, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_106 :
    m7hbbr_06ba_odBoxOk 6
      ⟨313, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_107 :
    m7hbbr_06ba_odBoxOk 6
      ⟨315, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_108 :
    m7hbbr_06ba_odBoxOk 6
      ⟨317, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_109 :
    m7hbbr_06ba_odBoxOk 6
      ⟨319, 321, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_110 :
    m7hbbr_06ba_odBoxOk 6
      ⟨321, 323, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_111 :
    m7hbbr_06ba_odBoxOk 6
      ⟨323, 325, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_112 :
    m7hbbr_06ba_odBoxOk 6
      ⟨325, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_113 :
    m7hbbr_06ba_odBoxOk 6
      ⟨327, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_114 :
    m7hbbr_06ba_odBoxOk 6
      ⟨329, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_115 :
    m7hbbr_06ba_odBoxOk 6
      ⟨331, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_116 :
    m7hbbr_06ba_odBoxOk 6
      ⟨333, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_117 :
    m7hbbr_06ba_odBoxOk 6
      ⟨335, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_118 :
    m7hbbr_06ba_odBoxOk 6
      ⟨337, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_119 :
    m7hbbr_06ba_odBoxOk 6
      ⟨339, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_120 :
    m7hbbr_06ba_odBoxOk 6
      ⟨341, 345, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_121 :
    m7hbbr_06ba_odBoxOk 6
      ⟨345, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_122 :
    m7hbbr_06ba_odBoxOk 6
      ⟨349, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_123 :
    m7hbbr_06ba_odBoxOk 6
      ⟨353, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_124 :
    m7hbbr_06ba_odBoxOk 6
      ⟨357, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_125 :
    m7hbbr_06ba_odBoxOk 6
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_126 :
    m7hbbr_06ba_odBoxOk 6
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_127 :
    m7hbbr_06ba_odBoxOk 6
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_128 :
    m7hbbr_06ba_odBoxOk 6
      ⟨373, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_129 :
    m7hbbr_06ba_odBoxOk 6
      ⟨377, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_130 :
    m7hbbr_06ba_odBoxOk 6
      ⟨381, 385, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_131 :
    m7hbbr_06ba_odBoxOk 6
      ⟨385, 389, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_132 :
    m7hbbr_06ba_odBoxOk 6
      ⟨389, 393, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_133 :
    m7hbbr_06ba_odBoxOk 6
      ⟨393, 397, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_134 :
    m7hbbr_06ba_odBoxOk 6
      ⟨397, 401, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_135 :
    m7hbbr_06ba_odBoxOk 6
      ⟨401, 409, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_136 :
    m7hbbr_06ba_odBoxOk 6
      ⟨409, 417, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_137 :
    m7hbbr_06ba_odBoxOk 6
      ⟨417, 425, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_138 :
    m7hbbr_06ba_odBoxOk 6
      ⟨425, 433, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_139 :
    m7hbbr_06ba_odBoxOk 6
      ⟨433, 441, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_140 :
    m7hbbr_06ba_odBoxOk 6
      ⟨441, 449, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_141 :
    m7hbbr_06ba_odBoxOk 6
      ⟨449, 457, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_142 :
    m7hbbr_06ba_odBoxOk 6
      ⟨457, 465, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_143 :
    m7hbbr_06ba_odBoxOk 6
      ⟨465, 473, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_144 :
    m7hbbr_06ba_odBoxOk 6
      ⟨473, 481, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_145 :
    m7hbbr_06ba_odBoxOk 6
      ⟨481, 489, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_146 :
    m7hbbr_06ba_odBoxOk 6
      ⟨489, 497, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_147 :
    m7hbbr_06ba_odBoxOk 6
      ⟨497, 505, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_148 :
    m7hbbr_06ba_odBoxOk 6
      ⟨505, 513, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_149 :
    m7hbbr_06ba_odBoxOk 6
      ⟨513, 529, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_150 :
    m7hbbr_06ba_odBoxOk 6
      ⟨529, 545, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_151 :
    m7hbbr_06ba_odBoxOk 6
      ⟨545, 561, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_152 :
    m7hbbr_06ba_odBoxOk 6
      ⟨561, 577, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_153 :
    m7hbbr_06ba_odBoxOk 6
      ⟨577, 593, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_154 :
    m7hbbr_06ba_odBoxOk 6
      ⟨593, 609, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_155 :
    m7hbbr_06ba_odBoxOk 6
      ⟨609, 625, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_156 :
    m7hbbr_06ba_odBoxOk 6
      ⟨625, 641, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_157 :
    m7hbbr_06ba_odBoxOk 6
      ⟨641, 657, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_158 :
    m7hbbr_06ba_odBoxOk 6
      ⟨657, 673, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_159 :
    m7hbbr_06ba_odBoxOk 6
      ⟨673, 689, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_160 :
    m7hbbr_06ba_odBoxOk 6
      ⟨689, 705, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_161 :
    m7hbbr_06ba_odBoxOk 6
      ⟨705, 721, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_162 :
    m7hbbr_06ba_odBoxOk 6
      ⟨721, 737, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_163 :
    m7hbbr_06ba_odBoxOk 6
      ⟨737, 769, 32, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_164 :
    m7hbbr_06ba_odBoxOk 6
      ⟨769, 801, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_165 :
    m7hbbr_06ba_odBoxOk 6
      ⟨801, 833, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_166 :
    m7hbbr_06ba_odBoxOk 6
      ⟨833, 865, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_167 :
    m7hbbr_06ba_odBoxOk 6
      ⟨865, 897, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_168 :
    m7hbbr_06ba_odBoxOk 6
      ⟨897, 929, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_169 :
    m7hbbr_06ba_odBoxOk 6
      ⟨929, 961, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_170 :
    m7hbbr_06ba_odBoxOk 6
      ⟨961, 993, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_171 :
    m7hbbr_06ba_odBoxOk 6
      ⟨993, 1025, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_172 :
    m7hbbr_06ba_odBoxOk 6
      ⟨1025, 1057, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_173 :
    m7hbbr_06ba_odBoxOk 6
      ⟨1057, 1089, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_174 :
    m7hbbr_06ba_odBoxOk 6
      ⟨1089, 1121, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_175 :
    m7hbbr_06ba_odBoxOk 6
      ⟨1121, 1153, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_176 :
    m7hbbr_06ba_odBoxOk 6
      ⟨1153, 1185, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_177 :
    m7hbbr_06ba_odBoxOk 6
      ⟨1185, 1249, 32, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_178 :
    m7hbbr_06ba_odBoxOk 6
      ⟨1249, 1313, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_179 :
    m7hbbr_06ba_odBoxOk 6
      ⟨1313, 1377, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_180 :
    m7hbbr_06ba_odBoxOk 6
      ⟨1377, 1441, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_181 :
    m7hbbr_06ba_odBoxOk 6
      ⟨2882, 2977, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_182 :
    m7hbbr_06ba_odBoxOk 6
      ⟨2977, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hbbr_06ba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 6
      48 1
      263 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 6
      48 1
      7 1 (m7hbbr_06ba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_59 <|
  hr
private theorem m7hbbr_06ba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 6
      48 1
      341 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 6
      48 1
      263 32 (m7hbbr_06ba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_119 <|
  hr
private theorem m7hbbr_06ba_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 6
      48 1
      1377 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 6
      48 1
      341 32 (m7hbbr_06ba_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_179 <|
  hr
private theorem m7hbbr_06ba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 6
      48 1
      1377 32 m7hbbr_06ba_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hbbr_06ba_od6_182 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hbbr_06ba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hbbr_06ba_pPos m7hbbr_06ba_pNeg m7hbbr_06ba_pPosCol m7hbbr_06ba_pNegCol
      32936 32960 88140 88185 64000 6
      48 1
      7 1 m7hbbr_06ba_od6_boxes = true :=
  m7hbbr_06ba_od6_ok_s0 <|
  m7hbbr_06ba_od6_ok_s1 <|
  m7hbbr_06ba_od6_ok_s2 <|
  m7hbbr_06ba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
