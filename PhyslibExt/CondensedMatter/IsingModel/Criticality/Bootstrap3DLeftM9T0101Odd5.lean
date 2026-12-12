/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0101Core

/-!
# Mixed Odd Chunk 5 for `[0.515,0.516]x[1.3835,1.384]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t01_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t01_01_od5_0 :
    m9t01_01_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_1 :
    m9t01_01_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_2 :
    m9t01_01_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_3 :
    m9t01_01_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_4 :
    m9t01_01_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_5 :
    m9t01_01_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_6 :
    m9t01_01_odBoxOk 5
      ⟨201, 202, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_7 :
    m9t01_01_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_8 :
    m9t01_01_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_9 :
    m9t01_01_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_10 :
    m9t01_01_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_11 :
    m9t01_01_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_12 :
    m9t01_01_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_13 :
    m9t01_01_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_14 :
    m9t01_01_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_15 :
    m9t01_01_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_16 :
    m9t01_01_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_17 :
    m9t01_01_odBoxOk 5
      ⟨414, 415, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_18 :
    m9t01_01_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_19 :
    m9t01_01_odBoxOk 5
      ⟨416, 417, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_20 :
    m9t01_01_odBoxOk 5
      ⟨417, 418, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_21 :
    m9t01_01_odBoxOk 5
      ⟨418, 419, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_22 :
    m9t01_01_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_23 :
    m9t01_01_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_24 :
    m9t01_01_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_25 :
    m9t01_01_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_26 :
    m9t01_01_odBoxOk 5
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_27 :
    m9t01_01_odBoxOk 5
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_28 :
    m9t01_01_odBoxOk 5
      ⟨425, 426, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_29 :
    m9t01_01_odBoxOk 5
      ⟨426, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_30 :
    m9t01_01_odBoxOk 5
      ⟨427, 428, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_31 :
    m9t01_01_odBoxOk 5
      ⟨428, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_32 :
    m9t01_01_odBoxOk 5
      ⟨429, 430, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_33 :
    m9t01_01_odBoxOk 5
      ⟨430, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_34 :
    m9t01_01_odBoxOk 5
      ⟨431, 432, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_35 :
    m9t01_01_odBoxOk 5
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_36 :
    m9t01_01_odBoxOk 5
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_37 :
    m9t01_01_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_38 :
    m9t01_01_odBoxOk 5
      ⟨435, 436, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_39 :
    m9t01_01_odBoxOk 5
      ⟨436, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_40 :
    m9t01_01_odBoxOk 5
      ⟨437, 438, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_41 :
    m9t01_01_odBoxOk 5
      ⟨438, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_42 :
    m9t01_01_odBoxOk 5
      ⟨439, 440, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_43 :
    m9t01_01_odBoxOk 5
      ⟨440, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_44 :
    m9t01_01_odBoxOk 5
      ⟨441, 442, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_45 :
    m9t01_01_odBoxOk 5
      ⟨442, 443, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_46 :
    m9t01_01_odBoxOk 5
      ⟨443, 444, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_47 :
    m9t01_01_odBoxOk 5
      ⟨444, 445, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_48 :
    m9t01_01_odBoxOk 5
      ⟨445, 446, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_49 :
    m9t01_01_odBoxOk 5
      ⟨446, 447, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_50 :
    m9t01_01_odBoxOk 5
      ⟨447, 448, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_51 :
    m9t01_01_odBoxOk 5
      ⟨448, 449, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_52 :
    m9t01_01_odBoxOk 5
      ⟨449, 450, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_53 :
    m9t01_01_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_54 :
    m9t01_01_odBoxOk 5
      ⟨451, 452, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_55 :
    m9t01_01_odBoxOk 5
      ⟨452, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_56 :
    m9t01_01_odBoxOk 5
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_57 :
    m9t01_01_odBoxOk 5
      ⟨227, 228, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_58 :
    m9t01_01_odBoxOk 5
      ⟨228, 229, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_59 :
    m9t01_01_odBoxOk 5
      ⟨229, 230, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_60 :
    m9t01_01_odBoxOk 5
      ⟨230, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_61 :
    m9t01_01_odBoxOk 5
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_62 :
    m9t01_01_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_63 :
    m9t01_01_odBoxOk 5
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_64 :
    m9t01_01_odBoxOk 5
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_65 :
    m9t01_01_odBoxOk 5
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_66 :
    m9t01_01_odBoxOk 5
      ⟨118, 119, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_67 :
    m9t01_01_odBoxOk 5
      ⟨119, 120, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_68 :
    m9t01_01_odBoxOk 5
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_69 :
    m9t01_01_odBoxOk 5
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_70 :
    m9t01_01_odBoxOk 5
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_71 :
    m9t01_01_odBoxOk 5
      ⟨123, 124, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_72 :
    m9t01_01_odBoxOk 5
      ⟨124, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_73 :
    m9t01_01_odBoxOk 5
      ⟨125, 126, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_74 :
    m9t01_01_odBoxOk 5
      ⟨126, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_75 :
    m9t01_01_odBoxOk 5
      ⟨127, 129, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_76 :
    m9t01_01_odBoxOk 5
      ⟨129, 131, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_77 :
    m9t01_01_odBoxOk 5
      ⟨131, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_78 :
    m9t01_01_odBoxOk 5
      ⟨133, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_79 :
    m9t01_01_odBoxOk 5
      ⟨135, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_80 :
    m9t01_01_odBoxOk 5
      ⟨137, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_81 :
    m9t01_01_odBoxOk 5
      ⟨139, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_82 :
    m9t01_01_odBoxOk 5
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_83 :
    m9t01_01_odBoxOk 5
      ⟨143, 145, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_84 :
    m9t01_01_odBoxOk 5
      ⟨145, 147, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_85 :
    m9t01_01_odBoxOk 5
      ⟨147, 151, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_86 :
    m9t01_01_odBoxOk 5
      ⟨151, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_87 :
    m9t01_01_odBoxOk 5
      ⟨155, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_88 :
    m9t01_01_odBoxOk 5
      ⟨159, 163, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_89 :
    m9t01_01_odBoxOk 5
      ⟨163, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_90 :
    m9t01_01_odBoxOk 5
      ⟨167, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_91 :
    m9t01_01_odBoxOk 5
      ⟨171, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_92 :
    m9t01_01_odBoxOk 5
      ⟨175, 179, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_93 :
    m9t01_01_odBoxOk 5
      ⟨179, 183, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_94 :
    m9t01_01_odBoxOk 5
      ⟨183, 187, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_95 :
    m9t01_01_odBoxOk 5
      ⟨187, 191, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_96 :
    m9t01_01_odBoxOk 5
      ⟨191, 195, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_97 :
    m9t01_01_odBoxOk 5
      ⟨195, 199, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_98 :
    m9t01_01_odBoxOk 5
      ⟨199, 203, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_99 :
    m9t01_01_odBoxOk 5
      ⟨203, 207, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_100 :
    m9t01_01_odBoxOk 5
      ⟨207, 211, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_101 :
    m9t01_01_odBoxOk 5
      ⟨211, 215, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_102 :
    m9t01_01_odBoxOk 5
      ⟨215, 223, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_103 :
    m9t01_01_odBoxOk 5
      ⟨223, 231, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_104 :
    m9t01_01_odBoxOk 5
      ⟨231, 239, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_105 :
    m9t01_01_odBoxOk 5
      ⟨239, 247, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_106 :
    m9t01_01_odBoxOk 5
      ⟨247, 255, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_107 :
    m9t01_01_odBoxOk 5
      ⟨255, 263, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_108 :
    m9t01_01_odBoxOk 5
      ⟨263, 271, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_109 :
    m9t01_01_odBoxOk 5
      ⟨271, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_110 :
    m9t01_01_odBoxOk 5
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_111 :
    m9t01_01_odBoxOk 5
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_112 :
    m9t01_01_odBoxOk 5
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_113 :
    m9t01_01_odBoxOk 5
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_114 :
    m9t01_01_odBoxOk 5
      ⟨311, 319, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_115 :
    m9t01_01_odBoxOk 5
      ⟨319, 327, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_116 :
    m9t01_01_odBoxOk 5
      ⟨327, 335, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_117 :
    m9t01_01_odBoxOk 5
      ⟨335, 343, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_118 :
    m9t01_01_odBoxOk 5
      ⟨343, 351, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_119 :
    m9t01_01_odBoxOk 5
      ⟨351, 367, 16, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_120 :
    m9t01_01_odBoxOk 5
      ⟨367, 383, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_121 :
    m9t01_01_odBoxOk 5
      ⟨383, 399, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_122 :
    m9t01_01_odBoxOk 5
      ⟨399, 415, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_123 :
    m9t01_01_odBoxOk 5
      ⟨415, 431, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_124 :
    m9t01_01_odBoxOk 5
      ⟨431, 447, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_125 :
    m9t01_01_odBoxOk 5
      ⟨447, 463, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_126 :
    m9t01_01_odBoxOk 5
      ⟨463, 479, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_127 :
    m9t01_01_odBoxOk 5
      ⟨479, 495, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_128 :
    m9t01_01_odBoxOk 5
      ⟨495, 511, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_129 :
    m9t01_01_odBoxOk 5
      ⟨511, 527, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_130 :
    m9t01_01_odBoxOk 5
      ⟨527, 543, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_131 :
    m9t01_01_odBoxOk 5
      ⟨543, 559, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_132 :
    m9t01_01_odBoxOk 5
      ⟨559, 591, 16, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_133 :
    m9t01_01_odBoxOk 5
      ⟨591, 623, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_134 :
    m9t01_01_odBoxOk 5
      ⟨623, 655, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_135 :
    m9t01_01_odBoxOk 5
      ⟨655, 687, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_136 :
    m9t01_01_odBoxOk 5
      ⟨687, 719, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_137 :
    m9t01_01_odBoxOk 5
      ⟨1438, 1487, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_138 :
    m9t01_01_odBoxOk 5
      ⟨1487, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_01_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_01_pPos m9t01_01_pNeg m9t01_01_pPosCol m9t01_01_pNegCol
      1030 1032 2767 2768 2000 5
      48 1
      230 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_01_pPos m9t01_01_pNeg m9t01_01_pPosCol m9t01_01_pNegCol
      1030 1032 2767 2768 2000 5
      48 1
      6 1 (m9t01_01_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_59 <|
  hr
private theorem m9t01_01_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_01_pPos m9t01_01_pNeg m9t01_01_pPosCol m9t01_01_pNegCol
      1030 1032 2767 2768 2000 5
      48 1
      367 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_01_pPos m9t01_01_pNeg m9t01_01_pPosCol m9t01_01_pNegCol
      1030 1032 2767 2768 2000 5
      48 1
      230 32 (m9t01_01_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_119 <|
  hr
private theorem m9t01_01_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_01_pPos m9t01_01_pNeg m9t01_01_pPosCol m9t01_01_pNegCol
      1030 1032 2767 2768 2000 5
      48 1
      367 16 m9t01_01_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_01_od5_138 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t01_01_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_01_pPos m9t01_01_pNeg m9t01_01_pPosCol m9t01_01_pNegCol
      1030 1032 2767 2768 2000 5
      48 1
      6 1 m9t01_01_od5_boxes = true :=
  m9t01_01_od5_ok_s0 <|
  m9t01_01_od5_ok_s1 <|
  m9t01_01_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
