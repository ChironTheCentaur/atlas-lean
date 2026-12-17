/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B04aabCore

/-!
# Mixed Odd Chunk 5 for `[0.5177,0.517787]x[1.3995,1.3996]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6r4b_04aab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4b_04aab_od5_0 :
    b6r4b_04aab_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_1 :
    b6r4b_04aab_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_2 :
    b6r4b_04aab_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_3 :
    b6r4b_04aab_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_4 :
    b6r4b_04aab_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_5 :
    b6r4b_04aab_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_6 :
    b6r4b_04aab_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_7 :
    b6r4b_04aab_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_8 :
    b6r4b_04aab_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_9 :
    b6r4b_04aab_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_10 :
    b6r4b_04aab_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_11 :
    b6r4b_04aab_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_12 :
    b6r4b_04aab_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_13 :
    b6r4b_04aab_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_14 :
    b6r4b_04aab_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_15 :
    b6r4b_04aab_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_16 :
    b6r4b_04aab_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_17 :
    b6r4b_04aab_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_18 :
    b6r4b_04aab_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_19 :
    b6r4b_04aab_odBoxOk 5
      ⟨416, 417, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_20 :
    b6r4b_04aab_odBoxOk 5
      ⟨417, 418, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_21 :
    b6r4b_04aab_odBoxOk 5
      ⟨418, 419, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_22 :
    b6r4b_04aab_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_23 :
    b6r4b_04aab_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_24 :
    b6r4b_04aab_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_25 :
    b6r4b_04aab_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_26 :
    b6r4b_04aab_odBoxOk 5
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_27 :
    b6r4b_04aab_odBoxOk 5
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_28 :
    b6r4b_04aab_odBoxOk 5
      ⟨425, 426, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_29 :
    b6r4b_04aab_odBoxOk 5
      ⟨426, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_30 :
    b6r4b_04aab_odBoxOk 5
      ⟨427, 428, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_31 :
    b6r4b_04aab_odBoxOk 5
      ⟨428, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_32 :
    b6r4b_04aab_odBoxOk 5
      ⟨429, 430, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_33 :
    b6r4b_04aab_odBoxOk 5
      ⟨430, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_34 :
    b6r4b_04aab_odBoxOk 5
      ⟨431, 432, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_35 :
    b6r4b_04aab_odBoxOk 5
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_36 :
    b6r4b_04aab_odBoxOk 5
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_37 :
    b6r4b_04aab_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_38 :
    b6r4b_04aab_odBoxOk 5
      ⟨435, 436, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_39 :
    b6r4b_04aab_odBoxOk 5
      ⟨436, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_40 :
    b6r4b_04aab_odBoxOk 5
      ⟨437, 438, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_41 :
    b6r4b_04aab_odBoxOk 5
      ⟨438, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_42 :
    b6r4b_04aab_odBoxOk 5
      ⟨439, 440, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_43 :
    b6r4b_04aab_odBoxOk 5
      ⟨440, 441, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_44 :
    b6r4b_04aab_odBoxOk 5
      ⟨441, 442, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_45 :
    b6r4b_04aab_odBoxOk 5
      ⟨442, 443, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_46 :
    b6r4b_04aab_odBoxOk 5
      ⟨443, 444, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_47 :
    b6r4b_04aab_odBoxOk 5
      ⟨444, 445, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_48 :
    b6r4b_04aab_odBoxOk 5
      ⟨445, 446, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_49 :
    b6r4b_04aab_odBoxOk 5
      ⟨446, 447, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_50 :
    b6r4b_04aab_odBoxOk 5
      ⟨447, 448, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_51 :
    b6r4b_04aab_odBoxOk 5
      ⟨448, 449, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_52 :
    b6r4b_04aab_odBoxOk 5
      ⟨449, 450, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_53 :
    b6r4b_04aab_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_54 :
    b6r4b_04aab_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_55 :
    b6r4b_04aab_odBoxOk 5
      ⟨452, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_56 :
    b6r4b_04aab_odBoxOk 5
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_57 :
    b6r4b_04aab_odBoxOk 5
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_58 :
    b6r4b_04aab_odBoxOk 5
      ⟨455, 457, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_59 :
    b6r4b_04aab_odBoxOk 5
      ⟨457, 459, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_60 :
    b6r4b_04aab_odBoxOk 5
      ⟨459, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_61 :
    b6r4b_04aab_odBoxOk 5
      ⟨461, 463, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_62 :
    b6r4b_04aab_odBoxOk 5
      ⟨463, 465, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_63 :
    b6r4b_04aab_odBoxOk 5
      ⟨465, 467, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_64 :
    b6r4b_04aab_odBoxOk 5
      ⟨467, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_65 :
    b6r4b_04aab_odBoxOk 5
      ⟨469, 471, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_66 :
    b6r4b_04aab_odBoxOk 5
      ⟨471, 475, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_67 :
    b6r4b_04aab_odBoxOk 5
      ⟨475, 479, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_68 :
    b6r4b_04aab_odBoxOk 5
      ⟨479, 483, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_69 :
    b6r4b_04aab_odBoxOk 5
      ⟨483, 487, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_70 :
    b6r4b_04aab_odBoxOk 5
      ⟨487, 491, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_71 :
    b6r4b_04aab_odBoxOk 5
      ⟨491, 495, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_72 :
    b6r4b_04aab_odBoxOk 5
      ⟨495, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_73 :
    b6r4b_04aab_odBoxOk 5
      ⟨499, 503, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_74 :
    b6r4b_04aab_odBoxOk 5
      ⟨503, 511, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_75 :
    b6r4b_04aab_odBoxOk 5
      ⟨511, 519, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_76 :
    b6r4b_04aab_odBoxOk 5
      ⟨519, 527, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_77 :
    b6r4b_04aab_odBoxOk 5
      ⟨527, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_78 :
    b6r4b_04aab_odBoxOk 5
      ⟨535, 543, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_79 :
    b6r4b_04aab_odBoxOk 5
      ⟨543, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_80 :
    b6r4b_04aab_odBoxOk 5
      ⟨551, 559, 64, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_81 :
    b6r4b_04aab_odBoxOk 5
      ⟨559, 567, 64, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_82 :
    b6r4b_04aab_odBoxOk 5
      ⟨567, 575, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_83 :
    b6r4b_04aab_odBoxOk 5
      ⟨575, 591, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_84 :
    b6r4b_04aab_odBoxOk 5
      ⟨591, 607, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_85 :
    b6r4b_04aab_odBoxOk 5
      ⟨607, 623, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_86 :
    b6r4b_04aab_odBoxOk 5
      ⟨623, 639, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_87 :
    b6r4b_04aab_odBoxOk 5
      ⟨639, 655, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_88 :
    b6r4b_04aab_odBoxOk 5
      ⟨655, 671, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_89 :
    b6r4b_04aab_odBoxOk 5
      ⟨671, 687, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_90 :
    b6r4b_04aab_odBoxOk 5
      ⟨687, 703, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_91 :
    b6r4b_04aab_odBoxOk 5
      ⟨703, 719, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_92 :
    b6r4b_04aab_odBoxOk 5
      ⟨719, 735, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_93 :
    b6r4b_04aab_odBoxOk 5
      ⟨735, 751, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_94 :
    b6r4b_04aab_odBoxOk 5
      ⟨751, 767, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_95 :
    b6r4b_04aab_odBoxOk 5
      ⟨767, 783, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_96 :
    b6r4b_04aab_odBoxOk 5
      ⟨783, 799, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_97 :
    b6r4b_04aab_odBoxOk 5
      ⟨799, 831, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_98 :
    b6r4b_04aab_odBoxOk 5
      ⟨831, 863, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_99 :
    b6r4b_04aab_odBoxOk 5
      ⟨863, 895, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_100 :
    b6r4b_04aab_odBoxOk 5
      ⟨895, 927, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_101 :
    b6r4b_04aab_odBoxOk 5
      ⟨927, 959, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_102 :
    b6r4b_04aab_odBoxOk 5
      ⟨959, 991, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_103 :
    b6r4b_04aab_odBoxOk 5
      ⟨991, 1023, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_104 :
    b6r4b_04aab_odBoxOk 5
      ⟨1023, 1055, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_105 :
    b6r4b_04aab_odBoxOk 5
      ⟨1055, 1087, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_106 :
    b6r4b_04aab_odBoxOk 5
      ⟨1087, 1119, 64, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_107 :
    b6r4b_04aab_odBoxOk 5
      ⟨1119, 1151, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_108 :
    b6r4b_04aab_odBoxOk 5
      ⟨1151, 1183, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_109 :
    b6r4b_04aab_odBoxOk 5
      ⟨1183, 1215, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_110 :
    b6r4b_04aab_odBoxOk 5
      ⟨1215, 1247, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_111 :
    b6r4b_04aab_odBoxOk 5
      ⟨1247, 1311, 64, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_112 :
    b6r4b_04aab_odBoxOk 5
      ⟨1311, 1375, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_113 :
    b6r4b_04aab_odBoxOk 5
      ⟨1375, 1439, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_114 :
    b6r4b_04aab_odBoxOk 5
      ⟨1439, 1503, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_115 :
    b6r4b_04aab_odBoxOk 5
      ⟨1503, 1567, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_116 :
    b6r4b_04aab_odBoxOk 5
      ⟨1567, 1631, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_117 :
    b6r4b_04aab_odBoxOk 5
      ⟨1631, 1695, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_118 :
    b6r4b_04aab_odBoxOk 5
      ⟨1695, 1759, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_119 :
    b6r4b_04aab_odBoxOk 5
      ⟨1759, 1823, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_120 :
    b6r4b_04aab_odBoxOk 5
      ⟨1823, 1887, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_121 :
    b6r4b_04aab_odBoxOk 5
      ⟨1887, 1951, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_122 :
    b6r4b_04aab_odBoxOk 5
      ⟨1951, 2079, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_123 :
    b6r4b_04aab_odBoxOk 5
      ⟨2079, 2207, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_124 :
    b6r4b_04aab_odBoxOk 5
      ⟨2207, 2335, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_125 :
    b6r4b_04aab_odBoxOk 5
      ⟨2335, 2463, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_126 :
    b6r4b_04aab_odBoxOk 5
      ⟨2463, 2591, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_127 :
    b6r4b_04aab_odBoxOk 5
      ⟨2591, 2719, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_128 :
    b6r4b_04aab_odBoxOk 5
      ⟨2719, 2847, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_129 :
    b6r4b_04aab_odBoxOk 5
      ⟨5694, 5919, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_130 :
    b6r4b_04aab_odBoxOk 5
      ⟨5919, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aab_pPos b6r4b_04aab_pNeg b6r4b_04aab_pPosCol b6r4b_04aab_pNegCol
      41416 41423 111960 111968 80000 5
      48 1
      459 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aab_pPos b6r4b_04aab_pNeg b6r4b_04aab_pPosCol b6r4b_04aab_pNegCol
      41416 41423 111960 111968 80000 5
      48 1
      6 1 (b6r4b_04aab_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_59 <|
  hr
private theorem b6r4b_04aab_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aab_pPos b6r4b_04aab_pNeg b6r4b_04aab_pPosCol b6r4b_04aab_pNegCol
      41416 41423 111960 111968 80000 5
      48 1
      1823 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aab_pPos b6r4b_04aab_pNeg b6r4b_04aab_pPosCol b6r4b_04aab_pNegCol
      41416 41423 111960 111968 80000 5
      48 1
      459 64 (b6r4b_04aab_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_119 <|
  hr
private theorem b6r4b_04aab_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aab_pPos b6r4b_04aab_pNeg b6r4b_04aab_pPosCol b6r4b_04aab_pNegCol
      41416 41423 111960 111968 80000 5
      48 1
      1823 64 b6r4b_04aab_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od5_130 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4b_04aab_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aab_pPos b6r4b_04aab_pNeg b6r4b_04aab_pPosCol b6r4b_04aab_pNegCol
      41416 41423 111960 111968 80000 5
      48 1
      6 1 b6r4b_04aab_od5_boxes = true :=
  b6r4b_04aab_od5_ok_s0 <|
  b6r4b_04aab_od5_ok_s1 <|
  b6r4b_04aab_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
