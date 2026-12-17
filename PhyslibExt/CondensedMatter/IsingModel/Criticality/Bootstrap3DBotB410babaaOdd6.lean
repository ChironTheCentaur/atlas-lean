/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaCore

/-!
# Mixed Odd Chunk 6 for `[0.517,0.51735]x[1.37375,1.374375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b4_10babaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10babaa_od6_0 :
    b4_10babaa_odBoxOk 6
      ⟨112, 113, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_1 :
    b4_10babaa_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_2 :
    b4_10babaa_odBoxOk 6
      ⟨114, 115, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_3 :
    b4_10babaa_odBoxOk 6
      ⟨230, 231, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_4 :
    b4_10babaa_odBoxOk 6
      ⟨231, 232, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_5 :
    b4_10babaa_odBoxOk 6
      ⟨232, 233, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_6 :
    b4_10babaa_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_7 :
    b4_10babaa_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_8 :
    b4_10babaa_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_9 :
    b4_10babaa_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_10 :
    b4_10babaa_odBoxOk 6
      ⟨237, 238, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_11 :
    b4_10babaa_odBoxOk 6
      ⟨476, 477, 64, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_12 :
    b4_10babaa_odBoxOk 6
      ⟨477, 478, 64, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_13 :
    b4_10babaa_odBoxOk 6
      ⟨478, 479, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_14 :
    b4_10babaa_odBoxOk 6
      ⟨479, 480, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_15 :
    b4_10babaa_odBoxOk 6
      ⟨480, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_16 :
    b4_10babaa_odBoxOk 6
      ⟨481, 482, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_17 :
    b4_10babaa_odBoxOk 6
      ⟨482, 483, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_18 :
    b4_10babaa_odBoxOk 6
      ⟨483, 484, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_19 :
    b4_10babaa_odBoxOk 6
      ⟨484, 485, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_20 :
    b4_10babaa_odBoxOk 6
      ⟨485, 486, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_21 :
    b4_10babaa_odBoxOk 6
      ⟨486, 487, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_22 :
    b4_10babaa_odBoxOk 6
      ⟨487, 488, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_23 :
    b4_10babaa_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_24 :
    b4_10babaa_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_25 :
    b4_10babaa_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_26 :
    b4_10babaa_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_27 :
    b4_10babaa_odBoxOk 6
      ⟨492, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_28 :
    b4_10babaa_odBoxOk 6
      ⟨493, 494, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_29 :
    b4_10babaa_odBoxOk 6
      ⟨247, 248, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_30 :
    b4_10babaa_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_31 :
    b4_10babaa_odBoxOk 6
      ⟨249, 250, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_32 :
    b4_10babaa_odBoxOk 6
      ⟨250, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_33 :
    b4_10babaa_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_34 :
    b4_10babaa_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_35 :
    b4_10babaa_odBoxOk 6
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_36 :
    b4_10babaa_odBoxOk 6
      ⟨254, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_37 :
    b4_10babaa_odBoxOk 6
      ⟨255, 256, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_38 :
    b4_10babaa_odBoxOk 6
      ⟨256, 257, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_39 :
    b4_10babaa_odBoxOk 6
      ⟨257, 259, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_40 :
    b4_10babaa_odBoxOk 6
      ⟨259, 261, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_41 :
    b4_10babaa_odBoxOk 6
      ⟨261, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_42 :
    b4_10babaa_odBoxOk 6
      ⟨263, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_43 :
    b4_10babaa_odBoxOk 6
      ⟨265, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_44 :
    b4_10babaa_odBoxOk 6
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_45 :
    b4_10babaa_odBoxOk 6
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_46 :
    b4_10babaa_odBoxOk 6
      ⟨271, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_47 :
    b4_10babaa_odBoxOk 6
      ⟨273, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_48 :
    b4_10babaa_odBoxOk 6
      ⟨275, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_49 :
    b4_10babaa_odBoxOk 6
      ⟨277, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_50 :
    b4_10babaa_odBoxOk 6
      ⟨279, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_51 :
    b4_10babaa_odBoxOk 6
      ⟨281, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_52 :
    b4_10babaa_odBoxOk 6
      ⟨283, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_53 :
    b4_10babaa_odBoxOk 6
      ⟨285, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_54 :
    b4_10babaa_odBoxOk 6
      ⟨287, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_55 :
    b4_10babaa_odBoxOk 6
      ⟨289, 291, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_56 :
    b4_10babaa_odBoxOk 6
      ⟨291, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_57 :
    b4_10babaa_odBoxOk 6
      ⟨293, 297, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_58 :
    b4_10babaa_odBoxOk 6
      ⟨297, 301, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_59 :
    b4_10babaa_odBoxOk 6
      ⟨301, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_60 :
    b4_10babaa_odBoxOk 6
      ⟨305, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_61 :
    b4_10babaa_odBoxOk 6
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_62 :
    b4_10babaa_odBoxOk 6
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_63 :
    b4_10babaa_odBoxOk 6
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_64 :
    b4_10babaa_odBoxOk 6
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_65 :
    b4_10babaa_odBoxOk 6
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_66 :
    b4_10babaa_odBoxOk 6
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_67 :
    b4_10babaa_odBoxOk 6
      ⟨333, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_68 :
    b4_10babaa_odBoxOk 6
      ⟨337, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_69 :
    b4_10babaa_odBoxOk 6
      ⟨341, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_70 :
    b4_10babaa_odBoxOk 6
      ⟨345, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_71 :
    b4_10babaa_odBoxOk 6
      ⟨349, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_72 :
    b4_10babaa_odBoxOk 6
      ⟨353, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_73 :
    b4_10babaa_odBoxOk 6
      ⟨357, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_74 :
    b4_10babaa_odBoxOk 6
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_75 :
    b4_10babaa_odBoxOk 6
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_76 :
    b4_10babaa_odBoxOk 6
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_77 :
    b4_10babaa_odBoxOk 6
      ⟨373, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_78 :
    b4_10babaa_odBoxOk 6
      ⟨377, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_79 :
    b4_10babaa_odBoxOk 6
      ⟨381, 385, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_80 :
    b4_10babaa_odBoxOk 6
      ⟨385, 389, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_81 :
    b4_10babaa_odBoxOk 6
      ⟨389, 393, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_82 :
    b4_10babaa_odBoxOk 6
      ⟨393, 397, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_83 :
    b4_10babaa_odBoxOk 6
      ⟨397, 401, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_84 :
    b4_10babaa_odBoxOk 6
      ⟨401, 405, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_85 :
    b4_10babaa_odBoxOk 6
      ⟨405, 409, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_86 :
    b4_10babaa_odBoxOk 6
      ⟨409, 413, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_87 :
    b4_10babaa_odBoxOk 6
      ⟨413, 417, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_88 :
    b4_10babaa_odBoxOk 6
      ⟨417, 421, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_89 :
    b4_10babaa_odBoxOk 6
      ⟨421, 425, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_90 :
    b4_10babaa_odBoxOk 6
      ⟨425, 429, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_91 :
    b4_10babaa_odBoxOk 6
      ⟨429, 433, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_92 :
    b4_10babaa_odBoxOk 6
      ⟨433, 437, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_93 :
    b4_10babaa_odBoxOk 6
      ⟨437, 441, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_94 :
    b4_10babaa_odBoxOk 6
      ⟨441, 449, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_95 :
    b4_10babaa_odBoxOk 6
      ⟨449, 457, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_96 :
    b4_10babaa_odBoxOk 6
      ⟨457, 465, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_97 :
    b4_10babaa_odBoxOk 6
      ⟨465, 473, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_98 :
    b4_10babaa_odBoxOk 6
      ⟨473, 481, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_99 :
    b4_10babaa_odBoxOk 6
      ⟨481, 489, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_100 :
    b4_10babaa_odBoxOk 6
      ⟨489, 497, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_101 :
    b4_10babaa_odBoxOk 6
      ⟨497, 505, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_102 :
    b4_10babaa_odBoxOk 6
      ⟨505, 513, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_103 :
    b4_10babaa_odBoxOk 6
      ⟨513, 521, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_104 :
    b4_10babaa_odBoxOk 6
      ⟨521, 529, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_105 :
    b4_10babaa_odBoxOk 6
      ⟨529, 537, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_106 :
    b4_10babaa_odBoxOk 6
      ⟨537, 545, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_107 :
    b4_10babaa_odBoxOk 6
      ⟨545, 553, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_108 :
    b4_10babaa_odBoxOk 6
      ⟨553, 561, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_109 :
    b4_10babaa_odBoxOk 6
      ⟨561, 569, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_110 :
    b4_10babaa_odBoxOk 6
      ⟨569, 577, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_111 :
    b4_10babaa_odBoxOk 6
      ⟨577, 593, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_112 :
    b4_10babaa_odBoxOk 6
      ⟨593, 609, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_113 :
    b4_10babaa_odBoxOk 6
      ⟨609, 625, 32, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_114 :
    b4_10babaa_odBoxOk 6
      ⟨625, 641, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_115 :
    b4_10babaa_odBoxOk 6
      ⟨641, 657, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_116 :
    b4_10babaa_odBoxOk 6
      ⟨657, 673, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_117 :
    b4_10babaa_odBoxOk 6
      ⟨673, 689, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_118 :
    b4_10babaa_odBoxOk 6
      ⟨689, 705, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_119 :
    b4_10babaa_odBoxOk 6
      ⟨705, 721, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_120 :
    b4_10babaa_odBoxOk 6
      ⟨721, 737, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_121 :
    b4_10babaa_odBoxOk 6
      ⟨737, 753, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_122 :
    b4_10babaa_odBoxOk 6
      ⟨753, 769, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_123 :
    b4_10babaa_odBoxOk 6
      ⟨769, 785, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_124 :
    b4_10babaa_odBoxOk 6
      ⟨785, 801, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_125 :
    b4_10babaa_odBoxOk 6
      ⟨801, 833, 32, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_126 :
    b4_10babaa_odBoxOk 6
      ⟨833, 865, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_127 :
    b4_10babaa_odBoxOk 6
      ⟨865, 897, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_128 :
    b4_10babaa_odBoxOk 6
      ⟨897, 929, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_129 :
    b4_10babaa_odBoxOk 6
      ⟨929, 961, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_130 :
    b4_10babaa_odBoxOk 6
      ⟨961, 993, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_131 :
    b4_10babaa_odBoxOk 6
      ⟨993, 1025, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_132 :
    b4_10babaa_odBoxOk 6
      ⟨1025, 1057, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_133 :
    b4_10babaa_odBoxOk 6
      ⟨1057, 1089, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_134 :
    b4_10babaa_odBoxOk 6
      ⟨1089, 1121, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_135 :
    b4_10babaa_odBoxOk 6
      ⟨1121, 1153, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_136 :
    b4_10babaa_odBoxOk 6
      ⟨1153, 1185, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_137 :
    b4_10babaa_odBoxOk 6
      ⟨1185, 1217, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_138 :
    b4_10babaa_odBoxOk 6
      ⟨1217, 1249, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_139 :
    b4_10babaa_odBoxOk 6
      ⟨1249, 1313, 32, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_140 :
    b4_10babaa_odBoxOk 6
      ⟨1313, 1377, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_141 :
    b4_10babaa_odBoxOk 6
      ⟨1377, 1441, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_142 :
    b4_10babaa_odBoxOk 6
      ⟨2882, 2977, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_143 :
    b4_10babaa_odBoxOk 6
      ⟨2977, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 6
      48 1
      305 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 6
      48 1
      7 1 (b4_10babaa_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_59 <|
  hr
private theorem b4_10babaa_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 6
      48 1
      721 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 6
      48 1
      305 32 (b4_10babaa_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_119 <|
  hr
private theorem b4_10babaa_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 6
      48 1
      721 32 b4_10babaa_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od6_143 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10babaa_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 6
      48 1
      7 1 b4_10babaa_od6_boxes = true :=
  b4_10babaa_od6_ok_s0 <|
  b4_10babaa_od6_ok_s1 <|
  b4_10babaa_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
