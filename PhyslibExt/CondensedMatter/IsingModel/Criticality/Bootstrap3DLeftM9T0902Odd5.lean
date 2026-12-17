/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0902Core

/-!
# Mixed Odd Chunk 5 for `[0.515,0.516]x[1.401,1.4015]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9t09_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_02_od5_0 :
    m9t09_02_odBoxOk 5
      ⟨96, 97, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_1 :
    m9t09_02_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_2 :
    m9t09_02_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_3 :
    m9t09_02_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_4 :
    m9t09_02_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_5 :
    m9t09_02_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_6 :
    m9t09_02_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_7 :
    m9t09_02_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_8 :
    m9t09_02_odBoxOk 5
      ⟨202, 203, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_9 :
    m9t09_02_odBoxOk 5
      ⟨203, 204, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_10 :
    m9t09_02_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_11 :
    m9t09_02_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_12 :
    m9t09_02_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_13 :
    m9t09_02_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_14 :
    m9t09_02_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_15 :
    m9t09_02_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_16 :
    m9t09_02_odBoxOk 5
      ⟨414, 415, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_17 :
    m9t09_02_odBoxOk 5
      ⟨415, 416, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_18 :
    m9t09_02_odBoxOk 5
      ⟨416, 417, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_19 :
    m9t09_02_odBoxOk 5
      ⟨417, 418, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_20 :
    m9t09_02_odBoxOk 5
      ⟨418, 419, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_21 :
    m9t09_02_odBoxOk 5
      ⟨419, 420, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_22 :
    m9t09_02_odBoxOk 5
      ⟨420, 421, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_23 :
    m9t09_02_odBoxOk 5
      ⟨421, 422, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_24 :
    m9t09_02_odBoxOk 5
      ⟨422, 423, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_25 :
    m9t09_02_odBoxOk 5
      ⟨423, 424, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_26 :
    m9t09_02_odBoxOk 5
      ⟨424, 425, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_27 :
    m9t09_02_odBoxOk 5
      ⟨425, 426, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_28 :
    m9t09_02_odBoxOk 5
      ⟨426, 427, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_29 :
    m9t09_02_odBoxOk 5
      ⟨427, 428, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_30 :
    m9t09_02_odBoxOk 5
      ⟨428, 429, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_31 :
    m9t09_02_odBoxOk 5
      ⟨429, 430, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_32 :
    m9t09_02_odBoxOk 5
      ⟨430, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_33 :
    m9t09_02_odBoxOk 5
      ⟨431, 432, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_34 :
    m9t09_02_odBoxOk 5
      ⟨432, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_35 :
    m9t09_02_odBoxOk 5
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_36 :
    m9t09_02_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_37 :
    m9t09_02_odBoxOk 5
      ⟨435, 436, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_38 :
    m9t09_02_odBoxOk 5
      ⟨436, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_39 :
    m9t09_02_odBoxOk 5
      ⟨437, 438, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_40 :
    m9t09_02_odBoxOk 5
      ⟨438, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_41 :
    m9t09_02_odBoxOk 5
      ⟨439, 440, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_42 :
    m9t09_02_odBoxOk 5
      ⟨440, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_43 :
    m9t09_02_odBoxOk 5
      ⟨441, 442, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_44 :
    m9t09_02_odBoxOk 5
      ⟨442, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_45 :
    m9t09_02_odBoxOk 5
      ⟨443, 444, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_46 :
    m9t09_02_odBoxOk 5
      ⟨444, 445, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_47 :
    m9t09_02_odBoxOk 5
      ⟨445, 446, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_48 :
    m9t09_02_odBoxOk 5
      ⟨446, 447, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_49 :
    m9t09_02_odBoxOk 5
      ⟨447, 448, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_50 :
    m9t09_02_odBoxOk 5
      ⟨448, 449, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_51 :
    m9t09_02_odBoxOk 5
      ⟨449, 450, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_52 :
    m9t09_02_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_53 :
    m9t09_02_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_54 :
    m9t09_02_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_55 :
    m9t09_02_odBoxOk 5
      ⟨453, 454, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_56 :
    m9t09_02_odBoxOk 5
      ⟨454, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_57 :
    m9t09_02_odBoxOk 5
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_58 :
    m9t09_02_odBoxOk 5
      ⟨456, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_59 :
    m9t09_02_odBoxOk 5
      ⟨457, 458, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_60 :
    m9t09_02_odBoxOk 5
      ⟨458, 459, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_61 :
    m9t09_02_odBoxOk 5
      ⟨459, 460, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_62 :
    m9t09_02_odBoxOk 5
      ⟨460, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_63 :
    m9t09_02_odBoxOk 5
      ⟨461, 462, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_64 :
    m9t09_02_odBoxOk 5
      ⟨462, 463, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_65 :
    m9t09_02_odBoxOk 5
      ⟨463, 464, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_66 :
    m9t09_02_odBoxOk 5
      ⟨232, 233, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_67 :
    m9t09_02_odBoxOk 5
      ⟨233, 234, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_68 :
    m9t09_02_odBoxOk 5
      ⟨234, 235, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_69 :
    m9t09_02_odBoxOk 5
      ⟨235, 236, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_70 :
    m9t09_02_odBoxOk 5
      ⟨236, 237, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_71 :
    m9t09_02_odBoxOk 5
      ⟨237, 238, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_72 :
    m9t09_02_odBoxOk 5
      ⟨238, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_73 :
    m9t09_02_odBoxOk 5
      ⟨239, 240, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_74 :
    m9t09_02_odBoxOk 5
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_75 :
    m9t09_02_odBoxOk 5
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_76 :
    m9t09_02_odBoxOk 5
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_77 :
    m9t09_02_odBoxOk 5
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_78 :
    m9t09_02_odBoxOk 5
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_79 :
    m9t09_02_odBoxOk 5
      ⟨245, 247, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_80 :
    m9t09_02_odBoxOk 5
      ⟨247, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_81 :
    m9t09_02_odBoxOk 5
      ⟨249, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_82 :
    m9t09_02_odBoxOk 5
      ⟨251, 253, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_83 :
    m9t09_02_odBoxOk 5
      ⟨253, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_84 :
    m9t09_02_odBoxOk 5
      ⟨255, 257, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_85 :
    m9t09_02_odBoxOk 5
      ⟨257, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_86 :
    m9t09_02_odBoxOk 5
      ⟨259, 261, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_87 :
    m9t09_02_odBoxOk 5
      ⟨261, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_88 :
    m9t09_02_odBoxOk 5
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_89 :
    m9t09_02_odBoxOk 5
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_90 :
    m9t09_02_odBoxOk 5
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_91 :
    m9t09_02_odBoxOk 5
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_92 :
    m9t09_02_odBoxOk 5
      ⟨271, 275, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_93 :
    m9t09_02_odBoxOk 5
      ⟨275, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_94 :
    m9t09_02_odBoxOk 5
      ⟨279, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_95 :
    m9t09_02_odBoxOk 5
      ⟨283, 287, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_96 :
    m9t09_02_odBoxOk 5
      ⟨287, 291, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_97 :
    m9t09_02_odBoxOk 5
      ⟨291, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_98 :
    m9t09_02_odBoxOk 5
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_99 :
    m9t09_02_odBoxOk 5
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_100 :
    m9t09_02_odBoxOk 5
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_101 :
    m9t09_02_odBoxOk 5
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_102 :
    m9t09_02_odBoxOk 5
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_103 :
    m9t09_02_odBoxOk 5
      ⟨315, 319, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_104 :
    m9t09_02_odBoxOk 5
      ⟨319, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_105 :
    m9t09_02_odBoxOk 5
      ⟨323, 327, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_106 :
    m9t09_02_odBoxOk 5
      ⟨327, 331, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_107 :
    m9t09_02_odBoxOk 5
      ⟨331, 335, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_108 :
    m9t09_02_odBoxOk 5
      ⟨335, 339, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_109 :
    m9t09_02_odBoxOk 5
      ⟨339, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_110 :
    m9t09_02_odBoxOk 5
      ⟨347, 355, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_111 :
    m9t09_02_odBoxOk 5
      ⟨355, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_112 :
    m9t09_02_odBoxOk 5
      ⟨363, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_113 :
    m9t09_02_odBoxOk 5
      ⟨371, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_114 :
    m9t09_02_odBoxOk 5
      ⟨379, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_115 :
    m9t09_02_odBoxOk 5
      ⟨387, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_116 :
    m9t09_02_odBoxOk 5
      ⟨395, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_117 :
    m9t09_02_odBoxOk 5
      ⟨403, 411, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_118 :
    m9t09_02_odBoxOk 5
      ⟨411, 419, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_119 :
    m9t09_02_odBoxOk 5
      ⟨419, 427, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_120 :
    m9t09_02_odBoxOk 5
      ⟨427, 435, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_121 :
    m9t09_02_odBoxOk 5
      ⟨435, 443, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_122 :
    m9t09_02_odBoxOk 5
      ⟨443, 451, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_123 :
    m9t09_02_odBoxOk 5
      ⟨451, 459, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_124 :
    m9t09_02_odBoxOk 5
      ⟨459, 467, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_125 :
    m9t09_02_odBoxOk 5
      ⟨467, 475, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_126 :
    m9t09_02_odBoxOk 5
      ⟨475, 483, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_127 :
    m9t09_02_odBoxOk 5
      ⟨483, 491, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_128 :
    m9t09_02_odBoxOk 5
      ⟨491, 507, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_129 :
    m9t09_02_odBoxOk 5
      ⟨507, 523, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_130 :
    m9t09_02_odBoxOk 5
      ⟨523, 539, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_131 :
    m9t09_02_odBoxOk 5
      ⟨539, 555, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_132 :
    m9t09_02_odBoxOk 5
      ⟨555, 571, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_133 :
    m9t09_02_odBoxOk 5
      ⟨571, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_134 :
    m9t09_02_odBoxOk 5
      ⟨587, 603, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_135 :
    m9t09_02_odBoxOk 5
      ⟨603, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_136 :
    m9t09_02_odBoxOk 5
      ⟨619, 635, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_137 :
    m9t09_02_odBoxOk 5
      ⟨635, 651, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_138 :
    m9t09_02_odBoxOk 5
      ⟨651, 667, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_139 :
    m9t09_02_odBoxOk 5
      ⟨667, 683, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_140 :
    m9t09_02_odBoxOk 5
      ⟨683, 699, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_141 :
    m9t09_02_odBoxOk 5
      ⟨699, 715, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_142 :
    m9t09_02_odBoxOk 5
      ⟨715, 747, 32, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_143 :
    m9t09_02_odBoxOk 5
      ⟨747, 779, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_144 :
    m9t09_02_odBoxOk 5
      ⟨779, 811, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_145 :
    m9t09_02_odBoxOk 5
      ⟨811, 843, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_146 :
    m9t09_02_odBoxOk 5
      ⟨843, 875, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_147 :
    m9t09_02_odBoxOk 5
      ⟨875, 907, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_148 :
    m9t09_02_odBoxOk 5
      ⟨907, 939, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_149 :
    m9t09_02_odBoxOk 5
      ⟨939, 971, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_150 :
    m9t09_02_odBoxOk 5
      ⟨971, 1003, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_151 :
    m9t09_02_odBoxOk 5
      ⟨1003, 1035, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_152 :
    m9t09_02_odBoxOk 5
      ⟨1035, 1067, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_153 :
    m9t09_02_odBoxOk 5
      ⟨1067, 1099, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_154 :
    m9t09_02_odBoxOk 5
      ⟨1099, 1131, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_155 :
    m9t09_02_odBoxOk 5
      ⟨1131, 1163, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_156 :
    m9t09_02_odBoxOk 5
      ⟨1163, 1227, 32, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_157 :
    m9t09_02_odBoxOk 5
      ⟨1227, 1291, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_158 :
    m9t09_02_odBoxOk 5
      ⟨1291, 1355, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_159 :
    m9t09_02_odBoxOk 5
      ⟨1355, 1419, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_160 :
    m9t09_02_odBoxOk 5
      ⟨2838, 2955, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_161 :
    m9t09_02_odBoxOk 5
      ⟨2955, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_02_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_02_pPos m9t09_02_pNeg m9t09_02_pPosCol m9t09_02_pNegCol
      1030 1032 2802 2803 2000 5
      48 1
      458 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_02_pPos m9t09_02_pNeg m9t09_02_pPosCol m9t09_02_pNegCol
      1030 1032 2802 2803 2000 5
      48 1
      6 1 (m9t09_02_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_59 <|
  hr
private theorem m9t09_02_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_02_pPos m9t09_02_pNeg m9t09_02_pPosCol m9t09_02_pNegCol
      1030 1032 2802 2803 2000 5
      48 1
      427 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_02_pPos m9t09_02_pNeg m9t09_02_pPosCol m9t09_02_pNegCol
      1030 1032 2802 2803 2000 5
      48 1
      458 64 (m9t09_02_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_119 <|
  hr
private theorem m9t09_02_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_02_pPos m9t09_02_pNeg m9t09_02_pPosCol m9t09_02_pNegCol
      1030 1032 2802 2803 2000 5
      48 1
      427 32 m9t09_02_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_02_od5_161 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t09_02_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_02_pPos m9t09_02_pNeg m9t09_02_pPosCol m9t09_02_pNegCol
      1030 1032 2802 2803 2000 5
      48 1
      6 1 m9t09_02_od5_boxes = true :=
  m9t09_02_od5_ok_s0 <|
  m9t09_02_od5_ok_s1 <|
  m9t09_02_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
