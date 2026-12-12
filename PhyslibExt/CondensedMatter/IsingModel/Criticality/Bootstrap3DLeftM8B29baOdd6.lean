/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B29baCore

/-!
# Mixed Odd Chunk 6 for `[0.516,0.517]x[1.3475,1.34875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m8b_29ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_29ba_od6_0 :
    m8b_29ba_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_1 :
    m8b_29ba_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_2 :
    m8b_29ba_odBoxOk 6
      ⟨114, 115, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_3 :
    m8b_29ba_odBoxOk 6
      ⟨230, 231, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_4 :
    m8b_29ba_odBoxOk 6
      ⟨231, 232, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_5 :
    m8b_29ba_odBoxOk 6
      ⟨232, 233, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_6 :
    m8b_29ba_odBoxOk 6
      ⟨233, 234, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_7 :
    m8b_29ba_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_8 :
    m8b_29ba_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_9 :
    m8b_29ba_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_10 :
    m8b_29ba_odBoxOk 6
      ⟨237, 238, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_11 :
    m8b_29ba_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_12 :
    m8b_29ba_odBoxOk 6
      ⟨239, 240, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_13 :
    m8b_29ba_odBoxOk 6
      ⟨480, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_14 :
    m8b_29ba_odBoxOk 6
      ⟨481, 482, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_15 :
    m8b_29ba_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_16 :
    m8b_29ba_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_17 :
    m8b_29ba_odBoxOk 6
      ⟨484, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_18 :
    m8b_29ba_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_19 :
    m8b_29ba_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_20 :
    m8b_29ba_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_21 :
    m8b_29ba_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_22 :
    m8b_29ba_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_23 :
    m8b_29ba_odBoxOk 6
      ⟨490, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_24 :
    m8b_29ba_odBoxOk 6
      ⟨491, 492, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_25 :
    m8b_29ba_odBoxOk 6
      ⟨492, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_26 :
    m8b_29ba_odBoxOk 6
      ⟨493, 494, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_27 :
    m8b_29ba_odBoxOk 6
      ⟨247, 248, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_28 :
    m8b_29ba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_29 :
    m8b_29ba_odBoxOk 6
      ⟨249, 250, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_30 :
    m8b_29ba_odBoxOk 6
      ⟨250, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_31 :
    m8b_29ba_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_32 :
    m8b_29ba_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_33 :
    m8b_29ba_odBoxOk 6
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_34 :
    m8b_29ba_odBoxOk 6
      ⟨254, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_35 :
    m8b_29ba_odBoxOk 6
      ⟨255, 256, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_36 :
    m8b_29ba_odBoxOk 6
      ⟨256, 257, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_37 :
    m8b_29ba_odBoxOk 6
      ⟨257, 258, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_38 :
    m8b_29ba_odBoxOk 6
      ⟨258, 259, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_39 :
    m8b_29ba_odBoxOk 6
      ⟨259, 261, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_40 :
    m8b_29ba_odBoxOk 6
      ⟨261, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_41 :
    m8b_29ba_odBoxOk 6
      ⟨263, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_42 :
    m8b_29ba_odBoxOk 6
      ⟨265, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_43 :
    m8b_29ba_odBoxOk 6
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_44 :
    m8b_29ba_odBoxOk 6
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_45 :
    m8b_29ba_odBoxOk 6
      ⟨271, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_46 :
    m8b_29ba_odBoxOk 6
      ⟨273, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_47 :
    m8b_29ba_odBoxOk 6
      ⟨275, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_48 :
    m8b_29ba_odBoxOk 6
      ⟨277, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_49 :
    m8b_29ba_odBoxOk 6
      ⟨279, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_50 :
    m8b_29ba_odBoxOk 6
      ⟨281, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_51 :
    m8b_29ba_odBoxOk 6
      ⟨283, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_52 :
    m8b_29ba_odBoxOk 6
      ⟨285, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_53 :
    m8b_29ba_odBoxOk 6
      ⟨287, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_54 :
    m8b_29ba_odBoxOk 6
      ⟨289, 291, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_55 :
    m8b_29ba_odBoxOk 6
      ⟨291, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_56 :
    m8b_29ba_odBoxOk 6
      ⟨293, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_57 :
    m8b_29ba_odBoxOk 6
      ⟨295, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_58 :
    m8b_29ba_odBoxOk 6
      ⟨297, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_59 :
    m8b_29ba_odBoxOk 6
      ⟨299, 303, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_60 :
    m8b_29ba_odBoxOk 6
      ⟨303, 307, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_61 :
    m8b_29ba_odBoxOk 6
      ⟨307, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_62 :
    m8b_29ba_odBoxOk 6
      ⟨311, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_63 :
    m8b_29ba_odBoxOk 6
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_64 :
    m8b_29ba_odBoxOk 6
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_65 :
    m8b_29ba_odBoxOk 6
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_66 :
    m8b_29ba_odBoxOk 6
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_67 :
    m8b_29ba_odBoxOk 6
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_68 :
    m8b_29ba_odBoxOk 6
      ⟨335, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_69 :
    m8b_29ba_odBoxOk 6
      ⟨339, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_70 :
    m8b_29ba_odBoxOk 6
      ⟨343, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_71 :
    m8b_29ba_odBoxOk 6
      ⟨347, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_72 :
    m8b_29ba_odBoxOk 6
      ⟨351, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_73 :
    m8b_29ba_odBoxOk 6
      ⟨355, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_74 :
    m8b_29ba_odBoxOk 6
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_75 :
    m8b_29ba_odBoxOk 6
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_76 :
    m8b_29ba_odBoxOk 6
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_77 :
    m8b_29ba_odBoxOk 6
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_78 :
    m8b_29ba_odBoxOk 6
      ⟨375, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_79 :
    m8b_29ba_odBoxOk 6
      ⟨379, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_80 :
    m8b_29ba_odBoxOk 6
      ⟨383, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_81 :
    m8b_29ba_odBoxOk 6
      ⟨387, 391, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_82 :
    m8b_29ba_odBoxOk 6
      ⟨391, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_83 :
    m8b_29ba_odBoxOk 6
      ⟨395, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_84 :
    m8b_29ba_odBoxOk 6
      ⟨399, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_85 :
    m8b_29ba_odBoxOk 6
      ⟨403, 407, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_86 :
    m8b_29ba_odBoxOk 6
      ⟨407, 411, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_87 :
    m8b_29ba_odBoxOk 6
      ⟨411, 415, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_88 :
    m8b_29ba_odBoxOk 6
      ⟨415, 419, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_89 :
    m8b_29ba_odBoxOk 6
      ⟨419, 423, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_90 :
    m8b_29ba_odBoxOk 6
      ⟨423, 427, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_91 :
    m8b_29ba_odBoxOk 6
      ⟨427, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_92 :
    m8b_29ba_odBoxOk 6
      ⟨431, 435, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_93 :
    m8b_29ba_odBoxOk 6
      ⟨435, 439, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_94 :
    m8b_29ba_odBoxOk 6
      ⟨439, 447, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_95 :
    m8b_29ba_odBoxOk 6
      ⟨447, 455, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_96 :
    m8b_29ba_odBoxOk 6
      ⟨455, 463, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_97 :
    m8b_29ba_odBoxOk 6
      ⟨463, 471, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_98 :
    m8b_29ba_odBoxOk 6
      ⟨471, 479, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_99 :
    m8b_29ba_odBoxOk 6
      ⟨479, 487, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_100 :
    m8b_29ba_odBoxOk 6
      ⟨487, 495, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_101 :
    m8b_29ba_odBoxOk 6
      ⟨495, 503, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_102 :
    m8b_29ba_odBoxOk 6
      ⟨503, 511, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_103 :
    m8b_29ba_odBoxOk 6
      ⟨511, 519, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_104 :
    m8b_29ba_odBoxOk 6
      ⟨519, 527, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_105 :
    m8b_29ba_odBoxOk 6
      ⟨527, 535, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_106 :
    m8b_29ba_odBoxOk 6
      ⟨535, 543, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_107 :
    m8b_29ba_odBoxOk 6
      ⟨543, 551, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_108 :
    m8b_29ba_odBoxOk 6
      ⟨551, 559, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_109 :
    m8b_29ba_odBoxOk 6
      ⟨559, 567, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_110 :
    m8b_29ba_odBoxOk 6
      ⟨567, 575, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_111 :
    m8b_29ba_odBoxOk 6
      ⟨575, 591, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_112 :
    m8b_29ba_odBoxOk 6
      ⟨591, 607, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_113 :
    m8b_29ba_odBoxOk 6
      ⟨607, 623, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_114 :
    m8b_29ba_odBoxOk 6
      ⟨623, 639, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_115 :
    m8b_29ba_odBoxOk 6
      ⟨639, 655, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_116 :
    m8b_29ba_odBoxOk 6
      ⟨655, 671, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_117 :
    m8b_29ba_odBoxOk 6
      ⟨671, 687, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_118 :
    m8b_29ba_odBoxOk 6
      ⟨687, 703, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_119 :
    m8b_29ba_odBoxOk 6
      ⟨703, 719, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_120 :
    m8b_29ba_odBoxOk 6
      ⟨719, 735, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_121 :
    m8b_29ba_odBoxOk 6
      ⟨735, 751, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_122 :
    m8b_29ba_odBoxOk 6
      ⟨751, 767, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_123 :
    m8b_29ba_odBoxOk 6
      ⟨767, 783, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_124 :
    m8b_29ba_odBoxOk 6
      ⟨783, 799, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_125 :
    m8b_29ba_odBoxOk 6
      ⟨799, 815, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_126 :
    m8b_29ba_odBoxOk 6
      ⟨815, 847, 32, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_127 :
    m8b_29ba_odBoxOk 6
      ⟨847, 879, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_128 :
    m8b_29ba_odBoxOk 6
      ⟨879, 911, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_129 :
    m8b_29ba_odBoxOk 6
      ⟨911, 943, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_130 :
    m8b_29ba_odBoxOk 6
      ⟨943, 975, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_131 :
    m8b_29ba_odBoxOk 6
      ⟨975, 1007, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_132 :
    m8b_29ba_odBoxOk 6
      ⟨1007, 1039, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_133 :
    m8b_29ba_odBoxOk 6
      ⟨1039, 1071, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_134 :
    m8b_29ba_odBoxOk 6
      ⟨1071, 1103, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_135 :
    m8b_29ba_odBoxOk 6
      ⟨1103, 1135, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_136 :
    m8b_29ba_odBoxOk 6
      ⟨1135, 1167, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_137 :
    m8b_29ba_odBoxOk 6
      ⟨1167, 1199, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_138 :
    m8b_29ba_odBoxOk 6
      ⟨1199, 1231, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_139 :
    m8b_29ba_odBoxOk 6
      ⟨1231, 1263, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_140 :
    m8b_29ba_odBoxOk 6
      ⟨1263, 1327, 32, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_141 :
    m8b_29ba_odBoxOk 6
      ⟨1327, 1391, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_142 :
    m8b_29ba_odBoxOk 6
      ⟨1391, 1455, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_143 :
    m8b_29ba_odBoxOk 6
      ⟨2910, 2991, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_144 :
    m8b_29ba_odBoxOk 6
      ⟨2991, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_29ba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ba_pPos m8b_29ba_pNeg m8b_29ba_pPosCol m8b_29ba_pNegCol
      2064 2068 5390 5395 4000 6
      48 1
      303 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ba_pPos m8b_29ba_pNeg m8b_29ba_pPosCol m8b_29ba_pNegCol
      2064 2068 5390 5395 4000 6
      48 1
      7 1 (m8b_29ba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_59 <|
  hr
private theorem m8b_29ba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ba_pPos m8b_29ba_pNeg m8b_29ba_pPosCol m8b_29ba_pNegCol
      2064 2068 5390 5395 4000 6
      48 1
      719 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ba_pPos m8b_29ba_pNeg m8b_29ba_pPosCol m8b_29ba_pNegCol
      2064 2068 5390 5395 4000 6
      48 1
      303 32 (m8b_29ba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_119 <|
  hr
private theorem m8b_29ba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ba_pPos m8b_29ba_pNeg m8b_29ba_pPosCol m8b_29ba_pNegCol
      2064 2068 5390 5395 4000 6
      48 1
      719 32 m8b_29ba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_29ba_od6_144 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_29ba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_29ba_pPos m8b_29ba_pNeg m8b_29ba_pPosCol m8b_29ba_pNegCol
      2064 2068 5390 5395 4000 6
      48 1
      7 1 m8b_29ba_od6_boxes = true :=
  m8b_29ba_od6_ok_s0 <|
  m8b_29ba_od6_ok_s1 <|
  m8b_29ba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
