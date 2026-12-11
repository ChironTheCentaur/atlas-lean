/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBB00bbCore

/-!
# Mixed Odd Chunk 5 for `[0.5165,0.517]x[1.373,1.3735]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9sbb_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sbb_00bb_od5_0 :
    m9sbb_00bb_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_1 :
    m9sbb_00bb_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_2 :
    m9sbb_00bb_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_3 :
    m9sbb_00bb_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_4 :
    m9sbb_00bb_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_5 :
    m9sbb_00bb_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_6 :
    m9sbb_00bb_odBoxOk 5
      ⟨400, 401, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_7 :
    m9sbb_00bb_odBoxOk 5
      ⟨401, 402, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_8 :
    m9sbb_00bb_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_9 :
    m9sbb_00bb_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_10 :
    m9sbb_00bb_odBoxOk 5
      ⟨404, 405, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_11 :
    m9sbb_00bb_odBoxOk 5
      ⟨405, 406, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_12 :
    m9sbb_00bb_odBoxOk 5
      ⟨406, 407, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_13 :
    m9sbb_00bb_odBoxOk 5
      ⟨407, 408, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_14 :
    m9sbb_00bb_odBoxOk 5
      ⟨408, 409, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_15 :
    m9sbb_00bb_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_16 :
    m9sbb_00bb_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_17 :
    m9sbb_00bb_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_18 :
    m9sbb_00bb_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_19 :
    m9sbb_00bb_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_20 :
    m9sbb_00bb_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_21 :
    m9sbb_00bb_odBoxOk 5
      ⟨415, 416, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_22 :
    m9sbb_00bb_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_23 :
    m9sbb_00bb_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_24 :
    m9sbb_00bb_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_25 :
    m9sbb_00bb_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_26 :
    m9sbb_00bb_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_27 :
    m9sbb_00bb_odBoxOk 5
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_28 :
    m9sbb_00bb_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_29 :
    m9sbb_00bb_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_30 :
    m9sbb_00bb_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_31 :
    m9sbb_00bb_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_32 :
    m9sbb_00bb_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_33 :
    m9sbb_00bb_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_34 :
    m9sbb_00bb_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_35 :
    m9sbb_00bb_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_36 :
    m9sbb_00bb_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_37 :
    m9sbb_00bb_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_38 :
    m9sbb_00bb_odBoxOk 5
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_39 :
    m9sbb_00bb_odBoxOk 5
      ⟨433, 434, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_40 :
    m9sbb_00bb_odBoxOk 5
      ⟨434, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_41 :
    m9sbb_00bb_odBoxOk 5
      ⟨435, 436, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_42 :
    m9sbb_00bb_odBoxOk 5
      ⟨436, 437, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_43 :
    m9sbb_00bb_odBoxOk 5
      ⟨437, 438, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_44 :
    m9sbb_00bb_odBoxOk 5
      ⟨438, 439, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_45 :
    m9sbb_00bb_odBoxOk 5
      ⟨439, 440, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_46 :
    m9sbb_00bb_odBoxOk 5
      ⟨440, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_47 :
    m9sbb_00bb_odBoxOk 5
      ⟨441, 442, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_48 :
    m9sbb_00bb_odBoxOk 5
      ⟨442, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_49 :
    m9sbb_00bb_odBoxOk 5
      ⟨443, 444, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_50 :
    m9sbb_00bb_odBoxOk 5
      ⟨444, 445, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_51 :
    m9sbb_00bb_odBoxOk 5
      ⟨445, 446, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_52 :
    m9sbb_00bb_odBoxOk 5
      ⟨892, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_53 :
    m9sbb_00bb_odBoxOk 5
      ⟨893, 894, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_54 :
    m9sbb_00bb_odBoxOk 5
      ⟨894, 895, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_55 :
    m9sbb_00bb_odBoxOk 5
      ⟨895, 896, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_56 :
    m9sbb_00bb_odBoxOk 5
      ⟨896, 897, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_57 :
    m9sbb_00bb_odBoxOk 5
      ⟨897, 898, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_58 :
    m9sbb_00bb_odBoxOk 5
      ⟨898, 899, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_59 :
    m9sbb_00bb_odBoxOk 5
      ⟨899, 900, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_60 :
    m9sbb_00bb_odBoxOk 5
      ⟨900, 901, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_61 :
    m9sbb_00bb_odBoxOk 5
      ⟨901, 902, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_62 :
    m9sbb_00bb_odBoxOk 5
      ⟨902, 903, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_63 :
    m9sbb_00bb_odBoxOk 5
      ⟨903, 904, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_64 :
    m9sbb_00bb_odBoxOk 5
      ⟨904, 905, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_65 :
    m9sbb_00bb_odBoxOk 5
      ⟨905, 906, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_66 :
    m9sbb_00bb_odBoxOk 5
      ⟨906, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_67 :
    m9sbb_00bb_odBoxOk 5
      ⟨907, 908, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_68 :
    m9sbb_00bb_odBoxOk 5
      ⟨454, 455, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_69 :
    m9sbb_00bb_odBoxOk 5
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_70 :
    m9sbb_00bb_odBoxOk 5
      ⟨456, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_71 :
    m9sbb_00bb_odBoxOk 5
      ⟨457, 458, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_72 :
    m9sbb_00bb_odBoxOk 5
      ⟨458, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_73 :
    m9sbb_00bb_odBoxOk 5
      ⟨459, 460, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_74 :
    m9sbb_00bb_odBoxOk 5
      ⟨460, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_75 :
    m9sbb_00bb_odBoxOk 5
      ⟨461, 463, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_76 :
    m9sbb_00bb_odBoxOk 5
      ⟨463, 465, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_77 :
    m9sbb_00bb_odBoxOk 5
      ⟨465, 467, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_78 :
    m9sbb_00bb_odBoxOk 5
      ⟨467, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_79 :
    m9sbb_00bb_odBoxOk 5
      ⟨469, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_80 :
    m9sbb_00bb_odBoxOk 5
      ⟨471, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_81 :
    m9sbb_00bb_odBoxOk 5
      ⟨473, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_82 :
    m9sbb_00bb_odBoxOk 5
      ⟨475, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_83 :
    m9sbb_00bb_odBoxOk 5
      ⟨477, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_84 :
    m9sbb_00bb_odBoxOk 5
      ⟨481, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_85 :
    m9sbb_00bb_odBoxOk 5
      ⟨485, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_86 :
    m9sbb_00bb_odBoxOk 5
      ⟨489, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_87 :
    m9sbb_00bb_odBoxOk 5
      ⟨493, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_88 :
    m9sbb_00bb_odBoxOk 5
      ⟨497, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_89 :
    m9sbb_00bb_odBoxOk 5
      ⟨501, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_90 :
    m9sbb_00bb_odBoxOk 5
      ⟨505, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_91 :
    m9sbb_00bb_odBoxOk 5
      ⟨509, 513, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_92 :
    m9sbb_00bb_odBoxOk 5
      ⟨513, 521, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_93 :
    m9sbb_00bb_odBoxOk 5
      ⟨521, 529, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_94 :
    m9sbb_00bb_odBoxOk 5
      ⟨529, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_95 :
    m9sbb_00bb_odBoxOk 5
      ⟨537, 545, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_96 :
    m9sbb_00bb_odBoxOk 5
      ⟨545, 553, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_97 :
    m9sbb_00bb_odBoxOk 5
      ⟨553, 561, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_98 :
    m9sbb_00bb_odBoxOk 5
      ⟨561, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_99 :
    m9sbb_00bb_odBoxOk 5
      ⟨569, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_100 :
    m9sbb_00bb_odBoxOk 5
      ⟨577, 585, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_101 :
    m9sbb_00bb_odBoxOk 5
      ⟨585, 593, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_102 :
    m9sbb_00bb_odBoxOk 5
      ⟨593, 601, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_103 :
    m9sbb_00bb_odBoxOk 5
      ⟨601, 617, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_104 :
    m9sbb_00bb_odBoxOk 5
      ⟨617, 633, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_105 :
    m9sbb_00bb_odBoxOk 5
      ⟨633, 649, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_106 :
    m9sbb_00bb_odBoxOk 5
      ⟨649, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_107 :
    m9sbb_00bb_odBoxOk 5
      ⟨665, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_108 :
    m9sbb_00bb_odBoxOk 5
      ⟨681, 697, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_109 :
    m9sbb_00bb_odBoxOk 5
      ⟨697, 713, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_110 :
    m9sbb_00bb_odBoxOk 5
      ⟨713, 729, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_111 :
    m9sbb_00bb_odBoxOk 5
      ⟨729, 745, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_112 :
    m9sbb_00bb_odBoxOk 5
      ⟨745, 761, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_113 :
    m9sbb_00bb_odBoxOk 5
      ⟨761, 777, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_114 :
    m9sbb_00bb_odBoxOk 5
      ⟨777, 793, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_115 :
    m9sbb_00bb_odBoxOk 5
      ⟨793, 809, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_116 :
    m9sbb_00bb_odBoxOk 5
      ⟨809, 825, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_117 :
    m9sbb_00bb_odBoxOk 5
      ⟨825, 841, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_118 :
    m9sbb_00bb_odBoxOk 5
      ⟨841, 857, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_119 :
    m9sbb_00bb_odBoxOk 5
      ⟨857, 873, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_120 :
    m9sbb_00bb_odBoxOk 5
      ⟨873, 889, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_121 :
    m9sbb_00bb_odBoxOk 5
      ⟨889, 921, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_122 :
    m9sbb_00bb_odBoxOk 5
      ⟨921, 953, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_123 :
    m9sbb_00bb_odBoxOk 5
      ⟨953, 985, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_124 :
    m9sbb_00bb_odBoxOk 5
      ⟨985, 1017, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_125 :
    m9sbb_00bb_odBoxOk 5
      ⟨1017, 1049, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_126 :
    m9sbb_00bb_odBoxOk 5
      ⟨1049, 1081, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_127 :
    m9sbb_00bb_odBoxOk 5
      ⟨1081, 1113, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_128 :
    m9sbb_00bb_odBoxOk 5
      ⟨1113, 1145, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_129 :
    m9sbb_00bb_odBoxOk 5
      ⟨1145, 1177, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_130 :
    m9sbb_00bb_odBoxOk 5
      ⟨1177, 1209, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_131 :
    m9sbb_00bb_odBoxOk 5
      ⟨1209, 1241, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_132 :
    m9sbb_00bb_odBoxOk 5
      ⟨1241, 1273, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_133 :
    m9sbb_00bb_odBoxOk 5
      ⟨1273, 1305, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_134 :
    m9sbb_00bb_odBoxOk 5
      ⟨1305, 1337, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_135 :
    m9sbb_00bb_odBoxOk 5
      ⟨1337, 1401, 64, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_136 :
    m9sbb_00bb_odBoxOk 5
      ⟨1401, 1465, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_137 :
    m9sbb_00bb_odBoxOk 5
      ⟨1465, 1529, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_138 :
    m9sbb_00bb_odBoxOk 5
      ⟨1529, 1593, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_139 :
    m9sbb_00bb_odBoxOk 5
      ⟨1593, 1657, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_140 :
    m9sbb_00bb_odBoxOk 5
      ⟨1657, 1721, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_141 :
    m9sbb_00bb_odBoxOk 5
      ⟨1721, 1785, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_142 :
    m9sbb_00bb_odBoxOk 5
      ⟨1785, 1849, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_143 :
    m9sbb_00bb_odBoxOk 5
      ⟨1849, 1913, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_144 :
    m9sbb_00bb_odBoxOk 5
      ⟨1913, 1977, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_145 :
    m9sbb_00bb_odBoxOk 5
      ⟨1977, 2041, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_146 :
    m9sbb_00bb_odBoxOk 5
      ⟨2041, 2169, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_147 :
    m9sbb_00bb_odBoxOk 5
      ⟨2169, 2297, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_148 :
    m9sbb_00bb_odBoxOk 5
      ⟨2297, 2425, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_149 :
    m9sbb_00bb_odBoxOk 5
      ⟨2425, 2553, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_150 :
    m9sbb_00bb_odBoxOk 5
      ⟨2553, 2681, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_151 :
    m9sbb_00bb_odBoxOk 5
      ⟨2681, 2809, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_152 :
    m9sbb_00bb_odBoxOk 5
      ⟨2809, 2937, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_153 :
    m9sbb_00bb_odBoxOk 5
      ⟨2937, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 5
      48 1
      900 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 5
      48 1
      6 1 (m9sbb_00bb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_59 <|
  hr
private theorem m9sbb_00bb_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 5
      48 1
      873 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 5
      48 1
      900 128 (m9sbb_00bb_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_119 <|
  hr
private theorem m9sbb_00bb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 5
      48 1
      873 64 m9sbb_00bb_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od5_153 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sbb_00bb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 5
      48 1
      6 1 m9sbb_00bb_od5_boxes = true :=
  m9sbb_00bb_od5_ok_s0 <|
  m9sbb_00bb_od5_ok_s1 <|
  m9sbb_00bb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
