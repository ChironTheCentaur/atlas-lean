/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bbbbbCore

/-!
# Mixed Odd Chunk 2 for `[0.513125,0.5135]x[1.334375,1.335]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7ba_08bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_08bbbbb_od2_0 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨24, 25, 8, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_1 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_2 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_3 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_4 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨53, 54, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_5 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨108, 109, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_6 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨109, 110, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_7 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_8 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_9 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨224, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_10 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨225, 226, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_11 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨226, 227, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_12 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨227, 228, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_13 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨228, 229, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_14 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨229, 230, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_15 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨230, 231, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_16 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨231, 232, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_17 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨232, 233, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_18 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨233, 235, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_19 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨235, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_20 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨237, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_21 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨239, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_22 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨241, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_23 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨243, 245, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_24 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨245, 247, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_25 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨247, 249, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_26 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨249, 251, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_27 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨251, 253, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_28 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨253, 255, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_29 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨255, 257, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_30 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨257, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_31 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨259, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_32 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨261, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_33 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨263, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_34 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨265, 267, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_35 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨267, 268, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_36 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨268, 269, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_37 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨269, 270, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_38 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨270, 271, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_39 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨271, 272, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_40 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨272, 273, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_41 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨273, 274, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_42 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨274, 275, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_43 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨275, 276, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_44 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨276, 277, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_45 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨277, 278, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_46 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨278, 279, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_47 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨279, 280, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_48 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨280, 281, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_49 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨281, 283, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_50 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨283, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_51 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨285, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_52 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨287, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_53 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨289, 291, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_54 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨291, 293, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_55 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨293, 295, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_56 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨295, 297, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_57 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨297, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_58 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨299, 301, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_59 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨301, 303, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_60 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨303, 305, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_61 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨305, 307, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_62 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨307, 309, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_63 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨309, 311, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_64 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨311, 313, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_65 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨313, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_66 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨317, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_67 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨321, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_68 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨325, 329, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_69 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨329, 333, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_70 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨333, 337, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_71 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨337, 341, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_72 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨341, 345, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_73 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨345, 349, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_74 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨349, 353, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_75 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨353, 357, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_76 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨357, 361, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_77 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨361, 365, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_78 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨365, 369, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_79 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨369, 373, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_80 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨373, 377, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_81 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨377, 381, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_82 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨381, 385, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_83 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨385, 389, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_84 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨389, 393, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_85 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨393, 397, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_86 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨397, 401, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_87 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨401, 405, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_88 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨405, 409, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_89 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨409, 413, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_90 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨413, 417, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_91 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨417, 421, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_92 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨421, 425, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_93 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨425, 429, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_94 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨429, 433, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_95 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨433, 437, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_96 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨437, 441, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_97 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨441, 445, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_98 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨445, 449, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_99 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨449, 453, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_100 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨453, 457, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_101 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨457, 461, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_102 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨461, 465, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_103 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨465, 469, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_104 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨469, 473, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_105 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨473, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_106 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨481, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_107 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨489, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_108 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨497, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_109 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨505, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_110 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨513, 521, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_111 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨521, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_112 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨529, 537, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_113 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨537, 545, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_114 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨545, 553, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_115 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨553, 561, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_116 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨561, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_117 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨569, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_118 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨577, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_119 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨585, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_120 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨593, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_121 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨601, 609, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_122 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨609, 617, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_123 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨617, 625, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_124 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨625, 633, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_125 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨633, 641, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_126 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨641, 649, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_127 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨649, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_128 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨665, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_129 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨681, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_130 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨697, 713, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_131 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨713, 729, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_132 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨729, 745, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_133 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨745, 761, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_134 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨761, 777, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_135 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨777, 793, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_136 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨793, 809, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_137 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨809, 825, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_138 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨825, 841, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_139 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨841, 857, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_140 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨857, 873, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_141 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨873, 889, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_142 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨889, 921, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_143 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨921, 953, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_144 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨953, 985, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_145 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨985, 1017, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_146 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1017, 1049, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_147 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1049, 1081, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_148 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1081, 1113, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_149 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1113, 1145, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_150 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1145, 1177, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_151 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1177, 1209, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_152 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1209, 1241, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_153 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1241, 1273, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_154 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1273, 1305, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_155 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1305, 1369, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_156 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1369, 1433, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_157 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1433, 1497, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_158 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1497, 1561, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_159 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1561, 1625, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_160 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1625, 1689, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_161 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1689, 1753, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_162 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1753, 1817, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_163 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1817, 1881, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_164 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1881, 1945, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_165 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨1945, 2009, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_166 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨2009, 2073, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_167 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨2073, 2137, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_168 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨2137, 2265, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_169 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨2265, 2393, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_170 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨2393, 2521, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_171 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨2521, 2649, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_172 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨2649, 2777, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_173 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨2777, 2905, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_174 :
    m7ba_08bbbbb_odBoxOk 2
      ⟨2905, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bbbbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbbb_pPos m7ba_08bbbbb_pNeg m7ba_08bbbbb_pPosCol m7ba_08bbbbb_pNegCol
      4105 4108 10675 10680 8000 2
      48 1
      303 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbbb_pPos m7ba_08bbbbb_pNeg m7ba_08bbbbb_pPosCol m7ba_08bbbbb_pNegCol
      4105 4108 10675 10680 8000 2
      48 1
      3 1 (m7ba_08bbbbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_59 <|
  hr
private theorem m7ba_08bbbbb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbbb_pPos m7ba_08bbbbb_pNeg m7ba_08bbbbb_pPosCol m7ba_08bbbbb_pNegCol
      4105 4108 10675 10680 8000 2
      48 1
      593 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbbb_pPos m7ba_08bbbbb_pNeg m7ba_08bbbbb_pPosCol m7ba_08bbbbb_pNegCol
      4105 4108 10675 10680 8000 2
      48 1
      303 64 (m7ba_08bbbbb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_119 <|
  hr
private theorem m7ba_08bbbbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbbb_pPos m7ba_08bbbbb_pNeg m7ba_08bbbbb_pPosCol m7ba_08bbbbb_pNegCol
      4105 4108 10675 10680 8000 2
      48 1
      593 64 m7ba_08bbbbb_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bbbbb_od2_174 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_08bbbbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bbbbb_pPos m7ba_08bbbbb_pNeg m7ba_08bbbbb_pPosCol m7ba_08bbbbb_pNegCol
      4105 4108 10675 10680 8000 2
      48 1
      3 1 m7ba_08bbbbb_od2_boxes = true :=
  m7ba_08bbbbb_od2_ok_s0 <|
  m7ba_08bbbbb_od2_ok_s1 <|
  m7ba_08bbbbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
