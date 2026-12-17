/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S202Core

/-!
# Mixed Odd Chunk 5 for `[0.517,0.5177]x[1.395,1.3955]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6s2_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2_02_od5_0 :
    b6s2_02_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_1 :
    b6s2_02_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_2 :
    b6s2_02_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_3 :
    b6s2_02_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_4 :
    b6s2_02_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_5 :
    b6s2_02_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_6 :
    b6s2_02_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_7 :
    b6s2_02_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_8 :
    b6s2_02_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_9 :
    b6s2_02_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_10 :
    b6s2_02_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_11 :
    b6s2_02_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_12 :
    b6s2_02_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_13 :
    b6s2_02_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_14 :
    b6s2_02_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_15 :
    b6s2_02_odBoxOk 5
      ⟨414, 415, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_16 :
    b6s2_02_odBoxOk 5
      ⟨415, 416, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_17 :
    b6s2_02_odBoxOk 5
      ⟨832, 833, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_18 :
    b6s2_02_odBoxOk 5
      ⟨833, 834, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_19 :
    b6s2_02_odBoxOk 5
      ⟨834, 835, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_20 :
    b6s2_02_odBoxOk 5
      ⟨835, 836, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_21 :
    b6s2_02_odBoxOk 5
      ⟨836, 837, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_22 :
    b6s2_02_odBoxOk 5
      ⟨837, 838, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_23 :
    b6s2_02_odBoxOk 5
      ⟨838, 839, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_24 :
    b6s2_02_odBoxOk 5
      ⟨839, 840, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_25 :
    b6s2_02_odBoxOk 5
      ⟨420, 421, 64, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_26 :
    b6s2_02_odBoxOk 5
      ⟨421, 422, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_27 :
    b6s2_02_odBoxOk 5
      ⟨422, 423, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_28 :
    b6s2_02_odBoxOk 5
      ⟨423, 424, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_29 :
    b6s2_02_odBoxOk 5
      ⟨424, 425, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_30 :
    b6s2_02_odBoxOk 5
      ⟨425, 426, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_31 :
    b6s2_02_odBoxOk 5
      ⟨426, 427, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_32 :
    b6s2_02_odBoxOk 5
      ⟨427, 428, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_33 :
    b6s2_02_odBoxOk 5
      ⟨428, 429, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_34 :
    b6s2_02_odBoxOk 5
      ⟨429, 430, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_35 :
    b6s2_02_odBoxOk 5
      ⟨430, 431, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_36 :
    b6s2_02_odBoxOk 5
      ⟨431, 432, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_37 :
    b6s2_02_odBoxOk 5
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_38 :
    b6s2_02_odBoxOk 5
      ⟨433, 434, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_39 :
    b6s2_02_odBoxOk 5
      ⟨434, 435, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_40 :
    b6s2_02_odBoxOk 5
      ⟨435, 436, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_41 :
    b6s2_02_odBoxOk 5
      ⟨436, 437, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_42 :
    b6s2_02_odBoxOk 5
      ⟨437, 438, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_43 :
    b6s2_02_odBoxOk 5
      ⟨438, 439, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_44 :
    b6s2_02_odBoxOk 5
      ⟨439, 440, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_45 :
    b6s2_02_odBoxOk 5
      ⟨440, 441, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_46 :
    b6s2_02_odBoxOk 5
      ⟨441, 442, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_47 :
    b6s2_02_odBoxOk 5
      ⟨442, 443, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_48 :
    b6s2_02_odBoxOk 5
      ⟨443, 444, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_49 :
    b6s2_02_odBoxOk 5
      ⟨444, 445, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_50 :
    b6s2_02_odBoxOk 5
      ⟨445, 446, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_51 :
    b6s2_02_odBoxOk 5
      ⟨446, 447, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_52 :
    b6s2_02_odBoxOk 5
      ⟨447, 448, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_53 :
    b6s2_02_odBoxOk 5
      ⟨448, 449, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_54 :
    b6s2_02_odBoxOk 5
      ⟨449, 450, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_55 :
    b6s2_02_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_56 :
    b6s2_02_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_57 :
    b6s2_02_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_58 :
    b6s2_02_odBoxOk 5
      ⟨453, 454, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_59 :
    b6s2_02_odBoxOk 5
      ⟨454, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_60 :
    b6s2_02_odBoxOk 5
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_61 :
    b6s2_02_odBoxOk 5
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_62 :
    b6s2_02_odBoxOk 5
      ⟨457, 458, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_63 :
    b6s2_02_odBoxOk 5
      ⟨229, 230, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_64 :
    b6s2_02_odBoxOk 5
      ⟨230, 231, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_65 :
    b6s2_02_odBoxOk 5
      ⟨231, 232, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_66 :
    b6s2_02_odBoxOk 5
      ⟨232, 233, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_67 :
    b6s2_02_odBoxOk 5
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_68 :
    b6s2_02_odBoxOk 5
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_69 :
    b6s2_02_odBoxOk 5
      ⟨235, 236, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_70 :
    b6s2_02_odBoxOk 5
      ⟨236, 237, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_71 :
    b6s2_02_odBoxOk 5
      ⟨237, 238, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_72 :
    b6s2_02_odBoxOk 5
      ⟨119, 120, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_73 :
    b6s2_02_odBoxOk 5
      ⟨120, 121, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_74 :
    b6s2_02_odBoxOk 5
      ⟨121, 122, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_75 :
    b6s2_02_odBoxOk 5
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_76 :
    b6s2_02_odBoxOk 5
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_77 :
    b6s2_02_odBoxOk 5
      ⟨124, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_78 :
    b6s2_02_odBoxOk 5
      ⟨125, 126, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_79 :
    b6s2_02_odBoxOk 5
      ⟨126, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_80 :
    b6s2_02_odBoxOk 5
      ⟨127, 128, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_81 :
    b6s2_02_odBoxOk 5
      ⟨64, 65, 8, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_82 :
    b6s2_02_odBoxOk 5
      ⟨65, 66, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_83 :
    b6s2_02_odBoxOk 5
      ⟨66, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_84 :
    b6s2_02_odBoxOk 5
      ⟨67, 68, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_85 :
    b6s2_02_odBoxOk 5
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_86 :
    b6s2_02_odBoxOk 5
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_87 :
    b6s2_02_odBoxOk 5
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_88 :
    b6s2_02_odBoxOk 5
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_89 :
    b6s2_02_odBoxOk 5
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_90 :
    b6s2_02_odBoxOk 5
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_91 :
    b6s2_02_odBoxOk 5
      ⟨37, 38, 4, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_92 :
    b6s2_02_odBoxOk 5
      ⟨38, 39, 4, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_93 :
    b6s2_02_odBoxOk 5
      ⟨39, 40, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_94 :
    b6s2_02_odBoxOk 5
      ⟨40, 41, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_95 :
    b6s2_02_odBoxOk 5
      ⟨41, 42, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_96 :
    b6s2_02_odBoxOk 5
      ⟨42, 43, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_97 :
    b6s2_02_odBoxOk 5
      ⟨43, 44, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_98 :
    b6s2_02_odBoxOk 5
      ⟨44, 45, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_99 :
    b6s2_02_odBoxOk 5
      ⟨45, 46, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_100 :
    b6s2_02_odBoxOk 5
      ⟨46, 47, 4, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_101 :
    b6s2_02_odBoxOk 5
      ⟨47, 48, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_102 :
    b6s2_02_odBoxOk 5
      ⟨48, 49, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_103 :
    b6s2_02_odBoxOk 5
      ⟨49, 50, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_104 :
    b6s2_02_odBoxOk 5
      ⟨50, 51, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_105 :
    b6s2_02_odBoxOk 5
      ⟨51, 53, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_106 :
    b6s2_02_odBoxOk 5
      ⟨53, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_107 :
    b6s2_02_odBoxOk 5
      ⟨55, 57, 4, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_108 :
    b6s2_02_odBoxOk 5
      ⟨57, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_109 :
    b6s2_02_odBoxOk 5
      ⟨59, 61, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_110 :
    b6s2_02_odBoxOk 5
      ⟨61, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_111 :
    b6s2_02_odBoxOk 5
      ⟨63, 65, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_112 :
    b6s2_02_odBoxOk 5
      ⟨65, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_113 :
    b6s2_02_odBoxOk 5
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_114 :
    b6s2_02_odBoxOk 5
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_115 :
    b6s2_02_odBoxOk 5
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_116 :
    b6s2_02_odBoxOk 5
      ⟨73, 75, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_117 :
    b6s2_02_odBoxOk 5
      ⟨75, 77, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_118 :
    b6s2_02_odBoxOk 5
      ⟨77, 79, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_119 :
    b6s2_02_odBoxOk 5
      ⟨79, 81, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_120 :
    b6s2_02_odBoxOk 5
      ⟨81, 85, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_121 :
    b6s2_02_odBoxOk 5
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_122 :
    b6s2_02_odBoxOk 5
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_123 :
    b6s2_02_odBoxOk 5
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_124 :
    b6s2_02_odBoxOk 5
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_125 :
    b6s2_02_odBoxOk 5
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_126 :
    b6s2_02_odBoxOk 5
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_127 :
    b6s2_02_odBoxOk 5
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_128 :
    b6s2_02_odBoxOk 5
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_129 :
    b6s2_02_odBoxOk 5
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_130 :
    b6s2_02_odBoxOk 5
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_131 :
    b6s2_02_odBoxOk 5
      ⟨125, 129, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_132 :
    b6s2_02_odBoxOk 5
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_133 :
    b6s2_02_odBoxOk 5
      ⟨133, 141, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_134 :
    b6s2_02_odBoxOk 5
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_135 :
    b6s2_02_odBoxOk 5
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_136 :
    b6s2_02_odBoxOk 5
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_137 :
    b6s2_02_odBoxOk 5
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_138 :
    b6s2_02_odBoxOk 5
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_139 :
    b6s2_02_odBoxOk 5
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 5
      48 1
      455 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 5
      48 1
      6 1 (b6s2_02_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_59 <|
  hr
private theorem b6s2_02_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 5
      48 1
      81 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 5
      48 1
      455 64 (b6s2_02_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_119 <|
  hr
private theorem b6s2_02_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 5
      48 1
      81 4 b6s2_02_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od5_139 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2_02_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 5
      48 1
      6 1 b6s2_02_od5_boxes = true :=
  b6s2_02_od5_ok_s0 <|
  b6s2_02_od5_ok_s1 <|
  b6s2_02_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
