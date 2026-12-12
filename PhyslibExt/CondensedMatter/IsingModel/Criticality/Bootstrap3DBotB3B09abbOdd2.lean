/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09abbCore

/-!
# Mixed Odd Chunk 2 for `[0.5177,0.5184]x[1.3155,1.317]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b3b_09abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09abb_od2_0 :
    b3b_09abb_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_1 :
    b3b_09abb_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_2 :
    b3b_09abb_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_3 :
    b3b_09abb_odBoxOk 2
      ⟨51, 52, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_4 :
    b3b_09abb_odBoxOk 2
      ⟨104, 105, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_5 :
    b3b_09abb_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_6 :
    b3b_09abb_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_7 :
    b3b_09abb_odBoxOk 2
      ⟨107, 108, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_8 :
    b3b_09abb_odBoxOk 2
      ⟨108, 109, 32, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_9 :
    b3b_09abb_odBoxOk 2
      ⟨218, 219, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_10 :
    b3b_09abb_odBoxOk 2
      ⟨219, 220, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_11 :
    b3b_09abb_odBoxOk 2
      ⟨220, 221, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_12 :
    b3b_09abb_odBoxOk 2
      ⟨442, 443, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_13 :
    b3b_09abb_odBoxOk 2
      ⟨443, 444, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_14 :
    b3b_09abb_odBoxOk 2
      ⟨444, 445, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_15 :
    b3b_09abb_odBoxOk 2
      ⟨445, 446, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_16 :
    b3b_09abb_odBoxOk 2
      ⟨446, 447, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_17 :
    b3b_09abb_odBoxOk 2
      ⟨447, 448, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_18 :
    b3b_09abb_odBoxOk 2
      ⟨448, 449, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_19 :
    b3b_09abb_odBoxOk 2
      ⟨449, 450, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_20 :
    b3b_09abb_odBoxOk 2
      ⟨450, 451, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_21 :
    b3b_09abb_odBoxOk 2
      ⟨451, 452, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_22 :
    b3b_09abb_odBoxOk 2
      ⟨452, 453, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_23 :
    b3b_09abb_odBoxOk 2
      ⟨453, 454, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_24 :
    b3b_09abb_odBoxOk 2
      ⟨227, 228, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_25 :
    b3b_09abb_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_26 :
    b3b_09abb_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_27 :
    b3b_09abb_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_28 :
    b3b_09abb_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_29 :
    b3b_09abb_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_30 :
    b3b_09abb_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_31 :
    b3b_09abb_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_32 :
    b3b_09abb_odBoxOk 2
      ⟨235, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_33 :
    b3b_09abb_odBoxOk 2
      ⟨237, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_34 :
    b3b_09abb_odBoxOk 2
      ⟨239, 241, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_35 :
    b3b_09abb_odBoxOk 2
      ⟨241, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_36 :
    b3b_09abb_odBoxOk 2
      ⟨243, 245, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_37 :
    b3b_09abb_odBoxOk 2
      ⟨245, 247, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_38 :
    b3b_09abb_odBoxOk 2
      ⟨247, 249, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_39 :
    b3b_09abb_odBoxOk 2
      ⟨249, 251, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_40 :
    b3b_09abb_odBoxOk 2
      ⟨251, 253, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_41 :
    b3b_09abb_odBoxOk 2
      ⟨253, 255, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_42 :
    b3b_09abb_odBoxOk 2
      ⟨255, 257, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_43 :
    b3b_09abb_odBoxOk 2
      ⟨257, 259, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_44 :
    b3b_09abb_odBoxOk 2
      ⟨259, 261, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_45 :
    b3b_09abb_odBoxOk 2
      ⟨261, 263, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_46 :
    b3b_09abb_odBoxOk 2
      ⟨263, 265, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_47 :
    b3b_09abb_odBoxOk 2
      ⟨265, 267, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_48 :
    b3b_09abb_odBoxOk 2
      ⟨267, 269, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_49 :
    b3b_09abb_odBoxOk 2
      ⟨269, 271, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_50 :
    b3b_09abb_odBoxOk 2
      ⟨271, 273, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_51 :
    b3b_09abb_odBoxOk 2
      ⟨273, 275, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_52 :
    b3b_09abb_odBoxOk 2
      ⟨275, 277, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_53 :
    b3b_09abb_odBoxOk 2
      ⟨277, 279, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_54 :
    b3b_09abb_odBoxOk 2
      ⟨279, 281, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_55 :
    b3b_09abb_odBoxOk 2
      ⟨281, 283, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_56 :
    b3b_09abb_odBoxOk 2
      ⟨283, 285, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_57 :
    b3b_09abb_odBoxOk 2
      ⟨285, 287, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_58 :
    b3b_09abb_odBoxOk 2
      ⟨287, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_59 :
    b3b_09abb_odBoxOk 2
      ⟨289, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_60 :
    b3b_09abb_odBoxOk 2
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_61 :
    b3b_09abb_odBoxOk 2
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_62 :
    b3b_09abb_odBoxOk 2
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_63 :
    b3b_09abb_odBoxOk 2
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_64 :
    b3b_09abb_odBoxOk 2
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_65 :
    b3b_09abb_odBoxOk 2
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_66 :
    b3b_09abb_odBoxOk 2
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_67 :
    b3b_09abb_odBoxOk 2
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_68 :
    b3b_09abb_odBoxOk 2
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_69 :
    b3b_09abb_odBoxOk 2
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_70 :
    b3b_09abb_odBoxOk 2
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_71 :
    b3b_09abb_odBoxOk 2
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_72 :
    b3b_09abb_odBoxOk 2
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_73 :
    b3b_09abb_odBoxOk 2
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_74 :
    b3b_09abb_odBoxOk 2
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_75 :
    b3b_09abb_odBoxOk 2
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_76 :
    b3b_09abb_odBoxOk 2
      ⟨307, 309, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_77 :
    b3b_09abb_odBoxOk 2
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_78 :
    b3b_09abb_odBoxOk 2
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_79 :
    b3b_09abb_odBoxOk 2
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_80 :
    b3b_09abb_odBoxOk 2
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_81 :
    b3b_09abb_odBoxOk 2
      ⟨317, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_82 :
    b3b_09abb_odBoxOk 2
      ⟨319, 321, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_83 :
    b3b_09abb_odBoxOk 2
      ⟨321, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_84 :
    b3b_09abb_odBoxOk 2
      ⟨325, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_85 :
    b3b_09abb_odBoxOk 2
      ⟨329, 333, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_86 :
    b3b_09abb_odBoxOk 2
      ⟨333, 337, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_87 :
    b3b_09abb_odBoxOk 2
      ⟨337, 341, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_88 :
    b3b_09abb_odBoxOk 2
      ⟨341, 345, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_89 :
    b3b_09abb_odBoxOk 2
      ⟨345, 349, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_90 :
    b3b_09abb_odBoxOk 2
      ⟨349, 353, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_91 :
    b3b_09abb_odBoxOk 2
      ⟨353, 361, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_92 :
    b3b_09abb_odBoxOk 2
      ⟨361, 369, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_93 :
    b3b_09abb_odBoxOk 2
      ⟨369, 377, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_94 :
    b3b_09abb_odBoxOk 2
      ⟨377, 385, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_95 :
    b3b_09abb_odBoxOk 2
      ⟨385, 393, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_96 :
    b3b_09abb_odBoxOk 2
      ⟨393, 401, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_97 :
    b3b_09abb_odBoxOk 2
      ⟨401, 409, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_98 :
    b3b_09abb_odBoxOk 2
      ⟨409, 417, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_99 :
    b3b_09abb_odBoxOk 2
      ⟨417, 425, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_100 :
    b3b_09abb_odBoxOk 2
      ⟨425, 433, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_101 :
    b3b_09abb_odBoxOk 2
      ⟨433, 449, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_102 :
    b3b_09abb_odBoxOk 2
      ⟨449, 465, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_103 :
    b3b_09abb_odBoxOk 2
      ⟨465, 481, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_104 :
    b3b_09abb_odBoxOk 2
      ⟨481, 497, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_105 :
    b3b_09abb_odBoxOk 2
      ⟨497, 513, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_106 :
    b3b_09abb_odBoxOk 2
      ⟨513, 529, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_107 :
    b3b_09abb_odBoxOk 2
      ⟨529, 545, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_108 :
    b3b_09abb_odBoxOk 2
      ⟨545, 561, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_109 :
    b3b_09abb_odBoxOk 2
      ⟨561, 577, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_110 :
    b3b_09abb_odBoxOk 2
      ⟨577, 593, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_111 :
    b3b_09abb_odBoxOk 2
      ⟨593, 609, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_112 :
    b3b_09abb_odBoxOk 2
      ⟨609, 625, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_113 :
    b3b_09abb_odBoxOk 2
      ⟨625, 657, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_114 :
    b3b_09abb_odBoxOk 2
      ⟨657, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_115 :
    b3b_09abb_odBoxOk 2
      ⟨689, 721, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_116 :
    b3b_09abb_odBoxOk 2
      ⟨721, 753, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_117 :
    b3b_09abb_odBoxOk 2
      ⟨753, 785, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_118 :
    b3b_09abb_odBoxOk 2
      ⟨785, 817, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_119 :
    b3b_09abb_odBoxOk 2
      ⟨817, 849, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_120 :
    b3b_09abb_odBoxOk 2
      ⟨849, 881, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_121 :
    b3b_09abb_odBoxOk 2
      ⟨881, 913, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_122 :
    b3b_09abb_odBoxOk 2
      ⟨913, 945, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_123 :
    b3b_09abb_odBoxOk 2
      ⟨945, 977, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_124 :
    b3b_09abb_odBoxOk 2
      ⟨977, 1041, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_125 :
    b3b_09abb_odBoxOk 2
      ⟨1041, 1105, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_126 :
    b3b_09abb_odBoxOk 2
      ⟨1105, 1169, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_127 :
    b3b_09abb_odBoxOk 2
      ⟨1169, 1233, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_128 :
    b3b_09abb_odBoxOk 2
      ⟨1233, 1297, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_129 :
    b3b_09abb_odBoxOk 2
      ⟨1297, 1361, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_130 :
    b3b_09abb_odBoxOk 2
      ⟨1361, 1425, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_131 :
    b3b_09abb_odBoxOk 2
      ⟨1425, 1489, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_132 :
    b3b_09abb_odBoxOk 2
      ⟨1489, 1617, 64, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_133 :
    b3b_09abb_odBoxOk 2
      ⟨1617, 1745, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_134 :
    b3b_09abb_odBoxOk 2
      ⟨1745, 1873, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_135 :
    b3b_09abb_odBoxOk 2
      ⟨1873, 2001, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_136 :
    b3b_09abb_odBoxOk 2
      ⟨2001, 2129, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_137 :
    b3b_09abb_odBoxOk 2
      ⟨2129, 2257, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_138 :
    b3b_09abb_odBoxOk 2
      ⟨2257, 2385, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_139 :
    b3b_09abb_odBoxOk 2
      ⟨2385, 2513, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_140 :
    b3b_09abb_odBoxOk 2
      ⟨2513, 2769, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_141 :
    b3b_09abb_odBoxOk 2
      ⟨2769, 3025, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_142 :
    b3b_09abb_odBoxOk 2
      ⟨3025, 3072, 64, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09abb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09abb_pPos b3b_09abb_pNeg b3b_09abb_pPosCol b3b_09abb_pNegCol
      5177 5184 13155 13170 10000 2
      48 1
      291 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09abb_pPos b3b_09abb_pNeg b3b_09abb_pPosCol b3b_09abb_pNegCol
      5177 5184 13155 13170 10000 2
      48 1
      3 1 (b3b_09abb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_59 <|
  hr
private theorem b3b_09abb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09abb_pPos b3b_09abb_pNeg b3b_09abb_pPosCol b3b_09abb_pNegCol
      5177 5184 13155 13170 10000 2
      48 1
      849 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09abb_pPos b3b_09abb_pNeg b3b_09abb_pPosCol b3b_09abb_pNegCol
      5177 5184 13155 13170 10000 2
      48 1
      291 64 (b3b_09abb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_119 <|
  hr
private theorem b3b_09abb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09abb_pPos b3b_09abb_pNeg b3b_09abb_pPosCol b3b_09abb_pNegCol
      5177 5184 13155 13170 10000 2
      48 1
      849 64 b3b_09abb_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09abb_od2_142 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_09abb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09abb_pPos b3b_09abb_pNeg b3b_09abb_pPosCol b3b_09abb_pNegCol
      5177 5184 13155 13170 10000 2
      48 1
      3 1 b3b_09abb_od2_boxes = true :=
  b3b_09abb_od2_ok_s0 <|
  b3b_09abb_od2_ok_s1 <|
  b3b_09abb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
