/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0202Core

/-!
# Mixed Odd Chunk 5 for `[0.515,0.516]x[1.387,1.3875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t02_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_02_od5_0 :
    m9t02_02_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_1 :
    m9t02_02_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_2 :
    m9t02_02_odBoxOk 5
      ⟨98, 99, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_3 :
    m9t02_02_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_4 :
    m9t02_02_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_5 :
    m9t02_02_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_6 :
    m9t02_02_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_7 :
    m9t02_02_odBoxOk 5
      ⟨202, 203, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_8 :
    m9t02_02_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_9 :
    m9t02_02_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_10 :
    m9t02_02_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_11 :
    m9t02_02_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_12 :
    m9t02_02_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_13 :
    m9t02_02_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_14 :
    m9t02_02_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_15 :
    m9t02_02_odBoxOk 5
      ⟨413, 414, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_16 :
    m9t02_02_odBoxOk 5
      ⟨414, 415, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_17 :
    m9t02_02_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_18 :
    m9t02_02_odBoxOk 5
      ⟨416, 417, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_19 :
    m9t02_02_odBoxOk 5
      ⟨417, 418, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_20 :
    m9t02_02_odBoxOk 5
      ⟨418, 419, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_21 :
    m9t02_02_odBoxOk 5
      ⟨419, 420, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_22 :
    m9t02_02_odBoxOk 5
      ⟨420, 421, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_23 :
    m9t02_02_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_24 :
    m9t02_02_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_25 :
    m9t02_02_odBoxOk 5
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_26 :
    m9t02_02_odBoxOk 5
      ⟨424, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_27 :
    m9t02_02_odBoxOk 5
      ⟨425, 426, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_28 :
    m9t02_02_odBoxOk 5
      ⟨426, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_29 :
    m9t02_02_odBoxOk 5
      ⟨427, 428, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_30 :
    m9t02_02_odBoxOk 5
      ⟨428, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_31 :
    m9t02_02_odBoxOk 5
      ⟨429, 430, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_32 :
    m9t02_02_odBoxOk 5
      ⟨430, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_33 :
    m9t02_02_odBoxOk 5
      ⟨431, 432, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_34 :
    m9t02_02_odBoxOk 5
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_35 :
    m9t02_02_odBoxOk 5
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_36 :
    m9t02_02_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_37 :
    m9t02_02_odBoxOk 5
      ⟨435, 436, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_38 :
    m9t02_02_odBoxOk 5
      ⟨436, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_39 :
    m9t02_02_odBoxOk 5
      ⟨437, 438, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_40 :
    m9t02_02_odBoxOk 5
      ⟨438, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_41 :
    m9t02_02_odBoxOk 5
      ⟨439, 440, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_42 :
    m9t02_02_odBoxOk 5
      ⟨440, 441, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_43 :
    m9t02_02_odBoxOk 5
      ⟨441, 442, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_44 :
    m9t02_02_odBoxOk 5
      ⟨442, 443, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_45 :
    m9t02_02_odBoxOk 5
      ⟨443, 444, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_46 :
    m9t02_02_odBoxOk 5
      ⟨444, 445, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_47 :
    m9t02_02_odBoxOk 5
      ⟨445, 446, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_48 :
    m9t02_02_odBoxOk 5
      ⟨446, 447, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_49 :
    m9t02_02_odBoxOk 5
      ⟨447, 448, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_50 :
    m9t02_02_odBoxOk 5
      ⟨448, 449, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_51 :
    m9t02_02_odBoxOk 5
      ⟨449, 450, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_52 :
    m9t02_02_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_53 :
    m9t02_02_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_54 :
    m9t02_02_odBoxOk 5
      ⟨452, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_55 :
    m9t02_02_odBoxOk 5
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_56 :
    m9t02_02_odBoxOk 5
      ⟨227, 228, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_57 :
    m9t02_02_odBoxOk 5
      ⟨228, 229, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_58 :
    m9t02_02_odBoxOk 5
      ⟨229, 230, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_59 :
    m9t02_02_odBoxOk 5
      ⟨230, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_60 :
    m9t02_02_odBoxOk 5
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_61 :
    m9t02_02_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_62 :
    m9t02_02_odBoxOk 5
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_63 :
    m9t02_02_odBoxOk 5
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_64 :
    m9t02_02_odBoxOk 5
      ⟨235, 237, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_65 :
    m9t02_02_odBoxOk 5
      ⟨237, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_66 :
    m9t02_02_odBoxOk 5
      ⟨239, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_67 :
    m9t02_02_odBoxOk 5
      ⟨241, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_68 :
    m9t02_02_odBoxOk 5
      ⟨243, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_69 :
    m9t02_02_odBoxOk 5
      ⟨245, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_70 :
    m9t02_02_odBoxOk 5
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_71 :
    m9t02_02_odBoxOk 5
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_72 :
    m9t02_02_odBoxOk 5
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_73 :
    m9t02_02_odBoxOk 5
      ⟨253, 257, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_74 :
    m9t02_02_odBoxOk 5
      ⟨257, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_75 :
    m9t02_02_odBoxOk 5
      ⟨261, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_76 :
    m9t02_02_odBoxOk 5
      ⟨265, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_77 :
    m9t02_02_odBoxOk 5
      ⟨269, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_78 :
    m9t02_02_odBoxOk 5
      ⟨273, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_79 :
    m9t02_02_odBoxOk 5
      ⟨277, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_80 :
    m9t02_02_odBoxOk 5
      ⟨281, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_81 :
    m9t02_02_odBoxOk 5
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_82 :
    m9t02_02_odBoxOk 5
      ⟨289, 293, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_83 :
    m9t02_02_odBoxOk 5
      ⟨293, 301, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_84 :
    m9t02_02_odBoxOk 5
      ⟨301, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_85 :
    m9t02_02_odBoxOk 5
      ⟨309, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_86 :
    m9t02_02_odBoxOk 5
      ⟨317, 325, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_87 :
    m9t02_02_odBoxOk 5
      ⟨325, 333, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_88 :
    m9t02_02_odBoxOk 5
      ⟨333, 341, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_89 :
    m9t02_02_odBoxOk 5
      ⟨341, 349, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_90 :
    m9t02_02_odBoxOk 5
      ⟨349, 357, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_91 :
    m9t02_02_odBoxOk 5
      ⟨357, 365, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_92 :
    m9t02_02_odBoxOk 5
      ⟨365, 373, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_93 :
    m9t02_02_odBoxOk 5
      ⟨373, 381, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_94 :
    m9t02_02_odBoxOk 5
      ⟨381, 389, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_95 :
    m9t02_02_odBoxOk 5
      ⟨389, 397, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_96 :
    m9t02_02_odBoxOk 5
      ⟨397, 405, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_97 :
    m9t02_02_odBoxOk 5
      ⟨405, 421, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_98 :
    m9t02_02_odBoxOk 5
      ⟨421, 437, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_99 :
    m9t02_02_odBoxOk 5
      ⟨437, 453, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_100 :
    m9t02_02_odBoxOk 5
      ⟨453, 469, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_101 :
    m9t02_02_odBoxOk 5
      ⟨469, 485, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_102 :
    m9t02_02_odBoxOk 5
      ⟨485, 501, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_103 :
    m9t02_02_odBoxOk 5
      ⟨501, 517, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_104 :
    m9t02_02_odBoxOk 5
      ⟨517, 533, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_105 :
    m9t02_02_odBoxOk 5
      ⟨533, 549, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_106 :
    m9t02_02_odBoxOk 5
      ⟨549, 565, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_107 :
    m9t02_02_odBoxOk 5
      ⟨565, 581, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_108 :
    m9t02_02_odBoxOk 5
      ⟨581, 597, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_109 :
    m9t02_02_odBoxOk 5
      ⟨597, 613, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_110 :
    m9t02_02_odBoxOk 5
      ⟨613, 629, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_111 :
    m9t02_02_odBoxOk 5
      ⟨629, 645, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_112 :
    m9t02_02_odBoxOk 5
      ⟨645, 661, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_113 :
    m9t02_02_odBoxOk 5
      ⟨661, 677, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_114 :
    m9t02_02_odBoxOk 5
      ⟨677, 709, 32, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_115 :
    m9t02_02_odBoxOk 5
      ⟨709, 741, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_116 :
    m9t02_02_odBoxOk 5
      ⟨741, 773, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_117 :
    m9t02_02_odBoxOk 5
      ⟨773, 805, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_118 :
    m9t02_02_odBoxOk 5
      ⟨805, 837, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_119 :
    m9t02_02_odBoxOk 5
      ⟨837, 869, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_120 :
    m9t02_02_odBoxOk 5
      ⟨869, 901, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_121 :
    m9t02_02_odBoxOk 5
      ⟨901, 933, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_122 :
    m9t02_02_odBoxOk 5
      ⟨933, 965, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_123 :
    m9t02_02_odBoxOk 5
      ⟨965, 997, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_124 :
    m9t02_02_odBoxOk 5
      ⟨997, 1029, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_125 :
    m9t02_02_odBoxOk 5
      ⟨1029, 1061, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_126 :
    m9t02_02_odBoxOk 5
      ⟨1061, 1125, 32, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_127 :
    m9t02_02_odBoxOk 5
      ⟨1125, 1189, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_128 :
    m9t02_02_odBoxOk 5
      ⟨1189, 1253, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_129 :
    m9t02_02_odBoxOk 5
      ⟨1253, 1317, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_130 :
    m9t02_02_odBoxOk 5
      ⟨1317, 1381, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_131 :
    m9t02_02_odBoxOk 5
      ⟨1381, 1445, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_132 :
    m9t02_02_odBoxOk 5
      ⟨1445, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_02_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 5
      48 1
      231 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 5
      48 1
      6 1 (m9t02_02_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_59 <|
  hr
private theorem m9t02_02_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 5
      48 1
      869 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 5
      48 1
      231 32 (m9t02_02_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_119 <|
  hr
private theorem m9t02_02_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 5
      48 1
      869 32 m9t02_02_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_02_od5_132 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t02_02_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_02_pPos m9t02_02_pNeg m9t02_02_pPosCol m9t02_02_pNegCol
      1030 1032 2774 2775 2000 5
      48 1
      6 1 m9t02_02_od5_boxes = true :=
  m9t02_02_od5_ok_s0 <|
  m9t02_02_od5_ok_s1 <|
  m9t02_02_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
