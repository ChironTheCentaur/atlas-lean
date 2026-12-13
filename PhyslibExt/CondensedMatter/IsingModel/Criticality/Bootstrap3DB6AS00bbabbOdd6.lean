/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB6AS00bbabbCore

/-!
# Mixed Odd Chunk 6 for `[0.518312,0.5184]x[1.392125,1.39225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6as_00bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6as_00bbabb_od6_0 :
    b6as_00bbabb_odBoxOk 6
      ⟨56, 57, 8, 41, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_1 :
    b6as_00bbabb_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_2 :
    b6as_00bbabb_odBoxOk 6
      ⟨58, 59, 8, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_3 :
    b6as_00bbabb_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_4 :
    b6as_00bbabb_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_5 :
    b6as_00bbabb_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_6 :
    b6as_00bbabb_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_7 :
    b6as_00bbabb_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_8 :
    b6as_00bbabb_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_9 :
    b6as_00bbabb_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_10 :
    b6as_00bbabb_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_11 :
    b6as_00bbabb_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_12 :
    b6as_00bbabb_odBoxOk 6
      ⟨249, 250, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_13 :
    b6as_00bbabb_odBoxOk 6
      ⟨500, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_14 :
    b6as_00bbabb_odBoxOk 6
      ⟨501, 502, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_15 :
    b6as_00bbabb_odBoxOk 6
      ⟨502, 503, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_16 :
    b6as_00bbabb_odBoxOk 6
      ⟨1006, 1007, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_17 :
    b6as_00bbabb_odBoxOk 6
      ⟨1007, 1008, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_18 :
    b6as_00bbabb_odBoxOk 6
      ⟨1008, 1009, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_19 :
    b6as_00bbabb_odBoxOk 6
      ⟨1009, 1010, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_20 :
    b6as_00bbabb_odBoxOk 6
      ⟨1010, 1011, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_21 :
    b6as_00bbabb_odBoxOk 6
      ⟨1011, 1012, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_22 :
    b6as_00bbabb_odBoxOk 6
      ⟨506, 507, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_23 :
    b6as_00bbabb_odBoxOk 6
      ⟨507, 508, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_24 :
    b6as_00bbabb_odBoxOk 6
      ⟨508, 509, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_25 :
    b6as_00bbabb_odBoxOk 6
      ⟨509, 510, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_26 :
    b6as_00bbabb_odBoxOk 6
      ⟨255, 256, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_27 :
    b6as_00bbabb_odBoxOk 6
      ⟨256, 257, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_28 :
    b6as_00bbabb_odBoxOk 6
      ⟨257, 258, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_29 :
    b6as_00bbabb_odBoxOk 6
      ⟨258, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_30 :
    b6as_00bbabb_odBoxOk 6
      ⟨259, 261, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_31 :
    b6as_00bbabb_odBoxOk 6
      ⟨261, 263, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_32 :
    b6as_00bbabb_odBoxOk 6
      ⟨263, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_33 :
    b6as_00bbabb_odBoxOk 6
      ⟨265, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_34 :
    b6as_00bbabb_odBoxOk 6
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_35 :
    b6as_00bbabb_odBoxOk 6
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_36 :
    b6as_00bbabb_odBoxOk 6
      ⟨271, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_37 :
    b6as_00bbabb_odBoxOk 6
      ⟨273, 277, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_38 :
    b6as_00bbabb_odBoxOk 6
      ⟨277, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_39 :
    b6as_00bbabb_odBoxOk 6
      ⟨281, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_40 :
    b6as_00bbabb_odBoxOk 6
      ⟨285, 289, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_41 :
    b6as_00bbabb_odBoxOk 6
      ⟨289, 293, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_42 :
    b6as_00bbabb_odBoxOk 6
      ⟨293, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_43 :
    b6as_00bbabb_odBoxOk 6
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_44 :
    b6as_00bbabb_odBoxOk 6
      ⟨301, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_45 :
    b6as_00bbabb_odBoxOk 6
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_46 :
    b6as_00bbabb_odBoxOk 6
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_47 :
    b6as_00bbabb_odBoxOk 6
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_48 :
    b6as_00bbabb_odBoxOk 6
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_49 :
    b6as_00bbabb_odBoxOk 6
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_50 :
    b6as_00bbabb_odBoxOk 6
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_51 :
    b6as_00bbabb_odBoxOk 6
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_52 :
    b6as_00bbabb_odBoxOk 6
      ⟨333, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_53 :
    b6as_00bbabb_odBoxOk 6
      ⟨337, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_54 :
    b6as_00bbabb_odBoxOk 6
      ⟨341, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_55 :
    b6as_00bbabb_odBoxOk 6
      ⟨345, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_56 :
    b6as_00bbabb_odBoxOk 6
      ⟨349, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_57 :
    b6as_00bbabb_odBoxOk 6
      ⟨353, 357, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_58 :
    b6as_00bbabb_odBoxOk 6
      ⟨357, 361, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_59 :
    b6as_00bbabb_odBoxOk 6
      ⟨361, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_60 :
    b6as_00bbabb_odBoxOk 6
      ⟨363, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_61 :
    b6as_00bbabb_odBoxOk 6
      ⟨365, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_62 :
    b6as_00bbabb_odBoxOk 6
      ⟨367, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_63 :
    b6as_00bbabb_odBoxOk 6
      ⟨369, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_64 :
    b6as_00bbabb_odBoxOk 6
      ⟨371, 373, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_65 :
    b6as_00bbabb_odBoxOk 6
      ⟨373, 375, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_66 :
    b6as_00bbabb_odBoxOk 6
      ⟨375, 377, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_67 :
    b6as_00bbabb_odBoxOk 6
      ⟨377, 379, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_68 :
    b6as_00bbabb_odBoxOk 6
      ⟨379, 381, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_69 :
    b6as_00bbabb_odBoxOk 6
      ⟨381, 383, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_70 :
    b6as_00bbabb_odBoxOk 6
      ⟨383, 384, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_71 :
    b6as_00bbabb_odBoxOk 6
      ⟨384, 385, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_72 :
    b6as_00bbabb_odBoxOk 6
      ⟨385, 386, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_73 :
    b6as_00bbabb_odBoxOk 6
      ⟨386, 387, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_74 :
    b6as_00bbabb_odBoxOk 6
      ⟨387, 388, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_75 :
    b6as_00bbabb_odBoxOk 6
      ⟨388, 389, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_76 :
    b6as_00bbabb_odBoxOk 6
      ⟨389, 390, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_77 :
    b6as_00bbabb_odBoxOk 6
      ⟨390, 391, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_78 :
    b6as_00bbabb_odBoxOk 6
      ⟨391, 392, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_79 :
    b6as_00bbabb_odBoxOk 6
      ⟨392, 393, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_80 :
    b6as_00bbabb_odBoxOk 6
      ⟨393, 394, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_81 :
    b6as_00bbabb_odBoxOk 6
      ⟨394, 395, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_82 :
    b6as_00bbabb_odBoxOk 6
      ⟨395, 396, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_83 :
    b6as_00bbabb_odBoxOk 6
      ⟨198, 199, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_84 :
    b6as_00bbabb_odBoxOk 6
      ⟨199, 200, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_85 :
    b6as_00bbabb_odBoxOk 6
      ⟨200, 201, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_86 :
    b6as_00bbabb_odBoxOk 6
      ⟨201, 202, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_87 :
    b6as_00bbabb_odBoxOk 6
      ⟨202, 203, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_88 :
    b6as_00bbabb_odBoxOk 6
      ⟨203, 204, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_89 :
    b6as_00bbabb_odBoxOk 6
      ⟨204, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_90 :
    b6as_00bbabb_odBoxOk 6
      ⟨205, 206, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_91 :
    b6as_00bbabb_odBoxOk 6
      ⟨103, 104, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_92 :
    b6as_00bbabb_odBoxOk 6
      ⟨104, 105, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_93 :
    b6as_00bbabb_odBoxOk 6
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_94 :
    b6as_00bbabb_odBoxOk 6
      ⟨106, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_95 :
    b6as_00bbabb_odBoxOk 6
      ⟨107, 108, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_96 :
    b6as_00bbabb_odBoxOk 6
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_97 :
    b6as_00bbabb_odBoxOk 6
      ⟨109, 110, 8, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_98 :
    b6as_00bbabb_odBoxOk 6
      ⟨110, 111, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_99 :
    b6as_00bbabb_odBoxOk 6
      ⟨111, 112, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_100 :
    b6as_00bbabb_odBoxOk 6
      ⟨56, 57, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_101 :
    b6as_00bbabb_odBoxOk 6
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_102 :
    b6as_00bbabb_odBoxOk 6
      ⟨58, 59, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_103 :
    b6as_00bbabb_odBoxOk 6
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_104 :
    b6as_00bbabb_odBoxOk 6
      ⟨60, 61, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_105 :
    b6as_00bbabb_odBoxOk 6
      ⟨61, 62, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_106 :
    b6as_00bbabb_odBoxOk 6
      ⟨62, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_107 :
    b6as_00bbabb_odBoxOk 6
      ⟨63, 64, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_108 :
    b6as_00bbabb_odBoxOk 6
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_109 :
    b6as_00bbabb_odBoxOk 6
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_110 :
    b6as_00bbabb_odBoxOk 6
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_111 :
    b6as_00bbabb_odBoxOk 6
      ⟨67, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_112 :
    b6as_00bbabb_odBoxOk 6
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_113 :
    b6as_00bbabb_odBoxOk 6
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_114 :
    b6as_00bbabb_odBoxOk 6
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_115 :
    b6as_00bbabb_odBoxOk 6
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_116 :
    b6as_00bbabb_odBoxOk 6
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_117 :
    b6as_00bbabb_odBoxOk 6
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_118 :
    b6as_00bbabb_odBoxOk 6
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_119 :
    b6as_00bbabb_odBoxOk 6
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_120 :
    b6as_00bbabb_odBoxOk 6
      ⟨85, 87, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_121 :
    b6as_00bbabb_odBoxOk 6
      ⟨87, 89, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_122 :
    b6as_00bbabb_odBoxOk 6
      ⟨89, 91, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_123 :
    b6as_00bbabb_odBoxOk 6
      ⟨91, 95, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_124 :
    b6as_00bbabb_odBoxOk 6
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_125 :
    b6as_00bbabb_odBoxOk 6
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_126 :
    b6as_00bbabb_odBoxOk 6
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_127 :
    b6as_00bbabb_odBoxOk 6
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_128 :
    b6as_00bbabb_odBoxOk 6
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_129 :
    b6as_00bbabb_odBoxOk 6
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_130 :
    b6as_00bbabb_odBoxOk 6
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_131 :
    b6as_00bbabb_odBoxOk 6
      ⟨123, 127, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_132 :
    b6as_00bbabb_odBoxOk 6
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_133 :
    b6as_00bbabb_odBoxOk 6
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_134 :
    b6as_00bbabb_odBoxOk 6
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_135 :
    b6as_00bbabb_odBoxOk 6
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_136 :
    b6as_00bbabb_odBoxOk 6
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_137 :
    b6as_00bbabb_odBoxOk 6
      ⟨147, 155, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_138 :
    b6as_00bbabb_odBoxOk 6
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_139 :
    b6as_00bbabb_odBoxOk 6
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_140 :
    b6as_00bbabb_odBoxOk 6
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_141 :
    b6as_00bbabb_odBoxOk 6
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_142 :
    b6as_00bbabb_odBoxOk 6
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6as_00bbabb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 6
      48 1
      363 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 6
      48 1
      7 1 (b6as_00bbabb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_59 <|
  hr
private theorem b6as_00bbabb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 6
      48 1
      85 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 6
      48 1
      363 32 (b6as_00bbabb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_119 <|
  hr
private theorem b6as_00bbabb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 6
      48 1
      85 4 b6as_00bbabb_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6as_00bbabb_od6_142 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6as_00bbabb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6as_00bbabb_pPos b6as_00bbabb_pNeg b6as_00bbabb_pPosCol b6as_00bbabb_pNegCol
      41465 41472 111370 111380 80000 6
      48 1
      7 1 b6as_00bbabb_od6_boxes = true :=
  b6as_00bbabb_od6_ok_s0 <|
  b6as_00bbabb_od6_ok_s1 <|
  b6as_00bbabb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
