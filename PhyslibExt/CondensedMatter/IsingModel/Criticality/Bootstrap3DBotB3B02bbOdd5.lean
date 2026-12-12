/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B02bbCore

/-!
# Mixed Odd Chunk 5 for `[0.517,0.5184]x[1.2765,1.278]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b3b_02bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_02bb_od5_0 :
    b3b_02bb_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_1 :
    b3b_02bb_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_2 :
    b3b_02bb_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_3 :
    b3b_02bb_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_4 :
    b3b_02bb_odBoxOk 5
      ⟨100, 101, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_5 :
    b3b_02bb_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_6 :
    b3b_02bb_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_7 :
    b3b_02bb_odBoxOk 5
      ⟨204, 205, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_8 :
    b3b_02bb_odBoxOk 5
      ⟨205, 206, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_9 :
    b3b_02bb_odBoxOk 5
      ⟨206, 207, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_10 :
    b3b_02bb_odBoxOk 5
      ⟨207, 208, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_11 :
    b3b_02bb_odBoxOk 5
      ⟨208, 209, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_12 :
    b3b_02bb_odBoxOk 5
      ⟨209, 210, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_13 :
    b3b_02bb_odBoxOk 5
      ⟨210, 211, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_14 :
    b3b_02bb_odBoxOk 5
      ⟨211, 212, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_15 :
    b3b_02bb_odBoxOk 5
      ⟨212, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_16 :
    b3b_02bb_odBoxOk 5
      ⟨213, 214, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_17 :
    b3b_02bb_odBoxOk 5
      ⟨214, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_18 :
    b3b_02bb_odBoxOk 5
      ⟨215, 216, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_19 :
    b3b_02bb_odBoxOk 5
      ⟨216, 217, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_20 :
    b3b_02bb_odBoxOk 5
      ⟨217, 218, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_21 :
    b3b_02bb_odBoxOk 5
      ⟨218, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_22 :
    b3b_02bb_odBoxOk 5
      ⟨219, 220, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_23 :
    b3b_02bb_odBoxOk 5
      ⟨110, 111, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_24 :
    b3b_02bb_odBoxOk 5
      ⟨111, 112, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_25 :
    b3b_02bb_odBoxOk 5
      ⟨112, 113, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_26 :
    b3b_02bb_odBoxOk 5
      ⟨113, 114, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_27 :
    b3b_02bb_odBoxOk 5
      ⟨114, 115, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_28 :
    b3b_02bb_odBoxOk 5
      ⟨115, 116, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_29 :
    b3b_02bb_odBoxOk 5
      ⟨116, 117, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_30 :
    b3b_02bb_odBoxOk 5
      ⟨117, 118, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_31 :
    b3b_02bb_odBoxOk 5
      ⟨118, 119, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_32 :
    b3b_02bb_odBoxOk 5
      ⟨119, 120, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_33 :
    b3b_02bb_odBoxOk 5
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_34 :
    b3b_02bb_odBoxOk 5
      ⟨121, 122, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_35 :
    b3b_02bb_odBoxOk 5
      ⟨122, 123, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_36 :
    b3b_02bb_odBoxOk 5
      ⟨123, 124, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_37 :
    b3b_02bb_odBoxOk 5
      ⟨124, 125, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_38 :
    b3b_02bb_odBoxOk 5
      ⟨125, 126, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_39 :
    b3b_02bb_odBoxOk 5
      ⟨126, 127, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_40 :
    b3b_02bb_odBoxOk 5
      ⟨254, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_41 :
    b3b_02bb_odBoxOk 5
      ⟨255, 256, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_42 :
    b3b_02bb_odBoxOk 5
      ⟨256, 257, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_43 :
    b3b_02bb_odBoxOk 5
      ⟨257, 258, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_44 :
    b3b_02bb_odBoxOk 5
      ⟨258, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_45 :
    b3b_02bb_odBoxOk 5
      ⟨259, 260, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_46 :
    b3b_02bb_odBoxOk 5
      ⟨260, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_47 :
    b3b_02bb_odBoxOk 5
      ⟨261, 262, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_48 :
    b3b_02bb_odBoxOk 5
      ⟨262, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_49 :
    b3b_02bb_odBoxOk 5
      ⟨263, 265, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_50 :
    b3b_02bb_odBoxOk 5
      ⟨265, 267, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_51 :
    b3b_02bb_odBoxOk 5
      ⟨267, 269, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_52 :
    b3b_02bb_odBoxOk 5
      ⟨269, 271, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_53 :
    b3b_02bb_odBoxOk 5
      ⟨271, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_54 :
    b3b_02bb_odBoxOk 5
      ⟨273, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_55 :
    b3b_02bb_odBoxOk 5
      ⟨275, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_56 :
    b3b_02bb_odBoxOk 5
      ⟨277, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_57 :
    b3b_02bb_odBoxOk 5
      ⟨279, 281, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_58 :
    b3b_02bb_odBoxOk 5
      ⟨281, 283, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_59 :
    b3b_02bb_odBoxOk 5
      ⟨283, 285, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_60 :
    b3b_02bb_odBoxOk 5
      ⟨285, 287, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_61 :
    b3b_02bb_odBoxOk 5
      ⟨287, 289, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_62 :
    b3b_02bb_odBoxOk 5
      ⟨289, 291, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_63 :
    b3b_02bb_odBoxOk 5
      ⟨291, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_64 :
    b3b_02bb_odBoxOk 5
      ⟨293, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_65 :
    b3b_02bb_odBoxOk 5
      ⟨295, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_66 :
    b3b_02bb_odBoxOk 5
      ⟨297, 301, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_67 :
    b3b_02bb_odBoxOk 5
      ⟨301, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_68 :
    b3b_02bb_odBoxOk 5
      ⟨305, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_69 :
    b3b_02bb_odBoxOk 5
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_70 :
    b3b_02bb_odBoxOk 5
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_71 :
    b3b_02bb_odBoxOk 5
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_72 :
    b3b_02bb_odBoxOk 5
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_73 :
    b3b_02bb_odBoxOk 5
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_74 :
    b3b_02bb_odBoxOk 5
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_75 :
    b3b_02bb_odBoxOk 5
      ⟨333, 337, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_76 :
    b3b_02bb_odBoxOk 5
      ⟨337, 341, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_77 :
    b3b_02bb_odBoxOk 5
      ⟨341, 345, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_78 :
    b3b_02bb_odBoxOk 5
      ⟨345, 349, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_79 :
    b3b_02bb_odBoxOk 5
      ⟨349, 357, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_80 :
    b3b_02bb_odBoxOk 5
      ⟨357, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_81 :
    b3b_02bb_odBoxOk 5
      ⟨365, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_82 :
    b3b_02bb_odBoxOk 5
      ⟨373, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_83 :
    b3b_02bb_odBoxOk 5
      ⟨381, 389, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_84 :
    b3b_02bb_odBoxOk 5
      ⟨389, 397, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_85 :
    b3b_02bb_odBoxOk 5
      ⟨397, 405, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_86 :
    b3b_02bb_odBoxOk 5
      ⟨405, 413, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_87 :
    b3b_02bb_odBoxOk 5
      ⟨413, 421, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_88 :
    b3b_02bb_odBoxOk 5
      ⟨421, 429, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_89 :
    b3b_02bb_odBoxOk 5
      ⟨429, 437, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_90 :
    b3b_02bb_odBoxOk 5
      ⟨437, 445, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_91 :
    b3b_02bb_odBoxOk 5
      ⟨445, 453, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_92 :
    b3b_02bb_odBoxOk 5
      ⟨453, 461, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_93 :
    b3b_02bb_odBoxOk 5
      ⟨461, 477, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_94 :
    b3b_02bb_odBoxOk 5
      ⟨477, 493, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_95 :
    b3b_02bb_odBoxOk 5
      ⟨493, 509, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_96 :
    b3b_02bb_odBoxOk 5
      ⟨509, 525, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_97 :
    b3b_02bb_odBoxOk 5
      ⟨525, 541, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_98 :
    b3b_02bb_odBoxOk 5
      ⟨541, 557, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_99 :
    b3b_02bb_odBoxOk 5
      ⟨557, 573, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_100 :
    b3b_02bb_odBoxOk 5
      ⟨573, 589, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_101 :
    b3b_02bb_odBoxOk 5
      ⟨589, 605, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_102 :
    b3b_02bb_odBoxOk 5
      ⟨605, 621, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_103 :
    b3b_02bb_odBoxOk 5
      ⟨621, 637, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_104 :
    b3b_02bb_odBoxOk 5
      ⟨637, 653, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_105 :
    b3b_02bb_odBoxOk 5
      ⟨653, 669, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_106 :
    b3b_02bb_odBoxOk 5
      ⟨669, 701, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_107 :
    b3b_02bb_odBoxOk 5
      ⟨701, 733, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_108 :
    b3b_02bb_odBoxOk 5
      ⟨733, 765, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_109 :
    b3b_02bb_odBoxOk 5
      ⟨765, 797, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_110 :
    b3b_02bb_odBoxOk 5
      ⟨797, 829, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_111 :
    b3b_02bb_odBoxOk 5
      ⟨829, 861, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_112 :
    b3b_02bb_odBoxOk 5
      ⟨861, 893, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_113 :
    b3b_02bb_odBoxOk 5
      ⟨893, 925, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_114 :
    b3b_02bb_odBoxOk 5
      ⟨925, 957, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_115 :
    b3b_02bb_odBoxOk 5
      ⟨957, 989, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_116 :
    b3b_02bb_odBoxOk 5
      ⟨989, 1021, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_117 :
    b3b_02bb_odBoxOk 5
      ⟨1021, 1053, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_118 :
    b3b_02bb_odBoxOk 5
      ⟨1053, 1085, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_119 :
    b3b_02bb_odBoxOk 5
      ⟨1085, 1149, 32, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_120 :
    b3b_02bb_odBoxOk 5
      ⟨1149, 1213, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_121 :
    b3b_02bb_odBoxOk 5
      ⟨1213, 1277, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_122 :
    b3b_02bb_odBoxOk 5
      ⟨1277, 1341, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_123 :
    b3b_02bb_odBoxOk 5
      ⟨1341, 1405, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_124 :
    b3b_02bb_odBoxOk 5
      ⟨1405, 1469, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_125 :
    b3b_02bb_odBoxOk 5
      ⟨1469, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02bb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_02bb_pPos b3b_02bb_pNeg b3b_02bb_pPosCol b3b_02bb_pNegCol
      5170 5184 12765 12780 10000 5
      48 1
      285 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_02bb_pPos b3b_02bb_pNeg b3b_02bb_pPosCol b3b_02bb_pNegCol
      5170 5184 12765 12780 10000 5
      48 1
      6 1 (b3b_02bb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_59 <|
  hr
private theorem b3b_02bb_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_02bb_pPos b3b_02bb_pNeg b3b_02bb_pPosCol b3b_02bb_pNegCol
      5170 5184 12765 12780 10000 5
      48 1
      1149 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_02bb_pPos b3b_02bb_pNeg b3b_02bb_pPosCol b3b_02bb_pNegCol
      5170 5184 12765 12780 10000 5
      48 1
      285 32 (b3b_02bb_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_119 <|
  hr
private theorem b3b_02bb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_02bb_pPos b3b_02bb_pNeg b3b_02bb_pPosCol b3b_02bb_pNegCol
      5170 5184 12765 12780 10000 5
      48 1
      1149 32 b3b_02bb_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02bb_od5_125 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_02bb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_02bb_pPos b3b_02bb_pNeg b3b_02bb_pPosCol b3b_02bb_pNegCol
      5170 5184 12765 12780 10000 5
      48 1
      6 1 b3b_02bb_od5_boxes = true :=
  b3b_02bb_od5_ok_s0 <|
  b3b_02bb_od5_ok_s1 <|
  b3b_02bb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
