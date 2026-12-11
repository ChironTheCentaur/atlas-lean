/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5A5SH00Core

/-!
# Mixed Odd Chunk 5 for `[0.517,0.51735]x[1.382083,1.382792]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b5a5sh_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5a5sh_00_od5_0 :
    b5a5sh_00_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_1 :
    b5a5sh_00_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_2 :
    b5a5sh_00_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_3 :
    b5a5sh_00_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_4 :
    b5a5sh_00_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_5 :
    b5a5sh_00_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_6 :
    b5a5sh_00_odBoxOk 5
      ⟨400, 401, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_7 :
    b5a5sh_00_odBoxOk 5
      ⟨401, 402, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_8 :
    b5a5sh_00_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_9 :
    b5a5sh_00_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_10 :
    b5a5sh_00_odBoxOk 5
      ⟨404, 405, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_11 :
    b5a5sh_00_odBoxOk 5
      ⟨405, 406, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_12 :
    b5a5sh_00_odBoxOk 5
      ⟨406, 407, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_13 :
    b5a5sh_00_odBoxOk 5
      ⟨407, 408, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_14 :
    b5a5sh_00_odBoxOk 5
      ⟨408, 409, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_15 :
    b5a5sh_00_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_16 :
    b5a5sh_00_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_17 :
    b5a5sh_00_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_18 :
    b5a5sh_00_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_19 :
    b5a5sh_00_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_20 :
    b5a5sh_00_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_21 :
    b5a5sh_00_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_22 :
    b5a5sh_00_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_23 :
    b5a5sh_00_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_24 :
    b5a5sh_00_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_25 :
    b5a5sh_00_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_26 :
    b5a5sh_00_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_27 :
    b5a5sh_00_odBoxOk 5
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_28 :
    b5a5sh_00_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_29 :
    b5a5sh_00_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_30 :
    b5a5sh_00_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_31 :
    b5a5sh_00_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_32 :
    b5a5sh_00_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_33 :
    b5a5sh_00_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_34 :
    b5a5sh_00_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_35 :
    b5a5sh_00_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_36 :
    b5a5sh_00_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_37 :
    b5a5sh_00_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_38 :
    b5a5sh_00_odBoxOk 5
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_39 :
    b5a5sh_00_odBoxOk 5
      ⟨433, 434, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_40 :
    b5a5sh_00_odBoxOk 5
      ⟨434, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_41 :
    b5a5sh_00_odBoxOk 5
      ⟨435, 436, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_42 :
    b5a5sh_00_odBoxOk 5
      ⟨436, 437, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_43 :
    b5a5sh_00_odBoxOk 5
      ⟨437, 438, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_44 :
    b5a5sh_00_odBoxOk 5
      ⟨438, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_45 :
    b5a5sh_00_odBoxOk 5
      ⟨439, 440, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_46 :
    b5a5sh_00_odBoxOk 5
      ⟨440, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_47 :
    b5a5sh_00_odBoxOk 5
      ⟨441, 442, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_48 :
    b5a5sh_00_odBoxOk 5
      ⟨442, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_49 :
    b5a5sh_00_odBoxOk 5
      ⟨443, 444, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_50 :
    b5a5sh_00_odBoxOk 5
      ⟨444, 445, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_51 :
    b5a5sh_00_odBoxOk 5
      ⟨445, 446, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_52 :
    b5a5sh_00_odBoxOk 5
      ⟨446, 447, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_53 :
    b5a5sh_00_odBoxOk 5
      ⟨447, 448, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_54 :
    b5a5sh_00_odBoxOk 5
      ⟨448, 449, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_55 :
    b5a5sh_00_odBoxOk 5
      ⟨449, 450, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_56 :
    b5a5sh_00_odBoxOk 5
      ⟨450, 451, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_57 :
    b5a5sh_00_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_58 :
    b5a5sh_00_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_59 :
    b5a5sh_00_odBoxOk 5
      ⟨453, 454, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_60 :
    b5a5sh_00_odBoxOk 5
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_61 :
    b5a5sh_00_odBoxOk 5
      ⟨455, 456, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_62 :
    b5a5sh_00_odBoxOk 5
      ⟨456, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_63 :
    b5a5sh_00_odBoxOk 5
      ⟨457, 458, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_64 :
    b5a5sh_00_odBoxOk 5
      ⟨229, 230, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_65 :
    b5a5sh_00_odBoxOk 5
      ⟨230, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_66 :
    b5a5sh_00_odBoxOk 5
      ⟨231, 232, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_67 :
    b5a5sh_00_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_68 :
    b5a5sh_00_odBoxOk 5
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_69 :
    b5a5sh_00_odBoxOk 5
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_70 :
    b5a5sh_00_odBoxOk 5
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_71 :
    b5a5sh_00_odBoxOk 5
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_72 :
    b5a5sh_00_odBoxOk 5
      ⟨237, 239, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_73 :
    b5a5sh_00_odBoxOk 5
      ⟨239, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_74 :
    b5a5sh_00_odBoxOk 5
      ⟨241, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_75 :
    b5a5sh_00_odBoxOk 5
      ⟨243, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_76 :
    b5a5sh_00_odBoxOk 5
      ⟨245, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_77 :
    b5a5sh_00_odBoxOk 5
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_78 :
    b5a5sh_00_odBoxOk 5
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_79 :
    b5a5sh_00_odBoxOk 5
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_80 :
    b5a5sh_00_odBoxOk 5
      ⟨253, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_81 :
    b5a5sh_00_odBoxOk 5
      ⟨255, 259, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_82 :
    b5a5sh_00_odBoxOk 5
      ⟨259, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_83 :
    b5a5sh_00_odBoxOk 5
      ⟨263, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_84 :
    b5a5sh_00_odBoxOk 5
      ⟨267, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_85 :
    b5a5sh_00_odBoxOk 5
      ⟨271, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_86 :
    b5a5sh_00_odBoxOk 5
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_87 :
    b5a5sh_00_odBoxOk 5
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_88 :
    b5a5sh_00_odBoxOk 5
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_89 :
    b5a5sh_00_odBoxOk 5
      ⟨287, 291, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_90 :
    b5a5sh_00_odBoxOk 5
      ⟨291, 295, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_91 :
    b5a5sh_00_odBoxOk 5
      ⟨295, 299, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_92 :
    b5a5sh_00_odBoxOk 5
      ⟨299, 307, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_93 :
    b5a5sh_00_odBoxOk 5
      ⟨307, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_94 :
    b5a5sh_00_odBoxOk 5
      ⟨315, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_95 :
    b5a5sh_00_odBoxOk 5
      ⟨323, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_96 :
    b5a5sh_00_odBoxOk 5
      ⟨331, 339, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_97 :
    b5a5sh_00_odBoxOk 5
      ⟨339, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_98 :
    b5a5sh_00_odBoxOk 5
      ⟨347, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_99 :
    b5a5sh_00_odBoxOk 5
      ⟨355, 363, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_100 :
    b5a5sh_00_odBoxOk 5
      ⟨363, 371, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_101 :
    b5a5sh_00_odBoxOk 5
      ⟨371, 379, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_102 :
    b5a5sh_00_odBoxOk 5
      ⟨379, 387, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_103 :
    b5a5sh_00_odBoxOk 5
      ⟨387, 395, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_104 :
    b5a5sh_00_odBoxOk 5
      ⟨395, 403, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_105 :
    b5a5sh_00_odBoxOk 5
      ⟨403, 411, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_106 :
    b5a5sh_00_odBoxOk 5
      ⟨411, 419, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_107 :
    b5a5sh_00_odBoxOk 5
      ⟨419, 427, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_108 :
    b5a5sh_00_odBoxOk 5
      ⟨427, 435, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_109 :
    b5a5sh_00_odBoxOk 5
      ⟨435, 451, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_110 :
    b5a5sh_00_odBoxOk 5
      ⟨451, 467, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_111 :
    b5a5sh_00_odBoxOk 5
      ⟨467, 483, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_112 :
    b5a5sh_00_odBoxOk 5
      ⟨483, 499, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_113 :
    b5a5sh_00_odBoxOk 5
      ⟨499, 515, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_114 :
    b5a5sh_00_odBoxOk 5
      ⟨515, 531, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_115 :
    b5a5sh_00_odBoxOk 5
      ⟨531, 547, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_116 :
    b5a5sh_00_odBoxOk 5
      ⟨547, 563, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_117 :
    b5a5sh_00_odBoxOk 5
      ⟨563, 579, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_118 :
    b5a5sh_00_odBoxOk 5
      ⟨579, 595, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_119 :
    b5a5sh_00_odBoxOk 5
      ⟨595, 611, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_120 :
    b5a5sh_00_odBoxOk 5
      ⟨611, 627, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_121 :
    b5a5sh_00_odBoxOk 5
      ⟨627, 643, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_122 :
    b5a5sh_00_odBoxOk 5
      ⟨643, 659, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_123 :
    b5a5sh_00_odBoxOk 5
      ⟨659, 675, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_124 :
    b5a5sh_00_odBoxOk 5
      ⟨675, 707, 32, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_125 :
    b5a5sh_00_odBoxOk 5
      ⟨707, 739, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_126 :
    b5a5sh_00_odBoxOk 5
      ⟨739, 771, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_127 :
    b5a5sh_00_odBoxOk 5
      ⟨771, 803, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_128 :
    b5a5sh_00_odBoxOk 5
      ⟨803, 835, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_129 :
    b5a5sh_00_odBoxOk 5
      ⟨835, 867, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_130 :
    b5a5sh_00_odBoxOk 5
      ⟨867, 899, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_131 :
    b5a5sh_00_odBoxOk 5
      ⟨899, 931, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_132 :
    b5a5sh_00_odBoxOk 5
      ⟨931, 963, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_133 :
    b5a5sh_00_odBoxOk 5
      ⟨963, 995, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_134 :
    b5a5sh_00_odBoxOk 5
      ⟨995, 1027, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_135 :
    b5a5sh_00_odBoxOk 5
      ⟨1027, 1091, 32, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_136 :
    b5a5sh_00_odBoxOk 5
      ⟨1091, 1155, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_137 :
    b5a5sh_00_odBoxOk 5
      ⟨1155, 1219, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_138 :
    b5a5sh_00_odBoxOk 5
      ⟨1219, 1283, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_139 :
    b5a5sh_00_odBoxOk 5
      ⟨1283, 1347, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_140 :
    b5a5sh_00_odBoxOk 5
      ⟨1347, 1411, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_141 :
    b5a5sh_00_odBoxOk 5
      ⟨2822, 2947, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_142 :
    b5a5sh_00_odBoxOk 5
      ⟨2947, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 5
      48 1
      454 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 5
      48 1
      6 1 (b5a5sh_00_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_59 <|
  hr
private theorem b5a5sh_00_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 5
      48 1
      611 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 5
      48 1
      454 64 (b5a5sh_00_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_119 <|
  hr
private theorem b5a5sh_00_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 5
      48 1
      611 32 b5a5sh_00_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od5_142 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5a5sh_00_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 5
      48 1
      6 1 b5a5sh_00_od5_boxes = true :=
  b5a5sh_00_od5_ok_s0 <|
  b5a5sh_00_od5_ok_s1 <|
  b5a5sh_00_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
