/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA04baaCore

/-!
# Mixed Odd Chunk 5 for `[0.5165,0.51675]x[1.36,1.360781]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9aaa_04baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_04baa_od5_0 :
    m9aaa_04baa_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_1 :
    m9aaa_04baa_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_2 :
    m9aaa_04baa_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_3 :
    m9aaa_04baa_odBoxOk 5
      ⟨197, 198, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_4 :
    m9aaa_04baa_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_5 :
    m9aaa_04baa_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_6 :
    m9aaa_04baa_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_7 :
    m9aaa_04baa_odBoxOk 5
      ⟨402, 403, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_8 :
    m9aaa_04baa_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_9 :
    m9aaa_04baa_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_10 :
    m9aaa_04baa_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_11 :
    m9aaa_04baa_odBoxOk 5
      ⟨406, 407, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_12 :
    m9aaa_04baa_odBoxOk 5
      ⟨407, 408, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_13 :
    m9aaa_04baa_odBoxOk 5
      ⟨408, 409, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_14 :
    m9aaa_04baa_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_15 :
    m9aaa_04baa_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_16 :
    m9aaa_04baa_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_17 :
    m9aaa_04baa_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_18 :
    m9aaa_04baa_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_19 :
    m9aaa_04baa_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_20 :
    m9aaa_04baa_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_21 :
    m9aaa_04baa_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_22 :
    m9aaa_04baa_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_23 :
    m9aaa_04baa_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_24 :
    m9aaa_04baa_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_25 :
    m9aaa_04baa_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_26 :
    m9aaa_04baa_odBoxOk 5
      ⟨421, 423, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_27 :
    m9aaa_04baa_odBoxOk 5
      ⟨423, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_28 :
    m9aaa_04baa_odBoxOk 5
      ⟨425, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_29 :
    m9aaa_04baa_odBoxOk 5
      ⟨427, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_30 :
    m9aaa_04baa_odBoxOk 5
      ⟨429, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_31 :
    m9aaa_04baa_odBoxOk 5
      ⟨431, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_32 :
    m9aaa_04baa_odBoxOk 5
      ⟨433, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_33 :
    m9aaa_04baa_odBoxOk 5
      ⟨435, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_34 :
    m9aaa_04baa_odBoxOk 5
      ⟨437, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_35 :
    m9aaa_04baa_odBoxOk 5
      ⟨439, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_36 :
    m9aaa_04baa_odBoxOk 5
      ⟨441, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_37 :
    m9aaa_04baa_odBoxOk 5
      ⟨443, 445, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_38 :
    m9aaa_04baa_odBoxOk 5
      ⟨445, 446, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_39 :
    m9aaa_04baa_odBoxOk 5
      ⟨446, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_40 :
    m9aaa_04baa_odBoxOk 5
      ⟨447, 448, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_41 :
    m9aaa_04baa_odBoxOk 5
      ⟨448, 449, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_42 :
    m9aaa_04baa_odBoxOk 5
      ⟨449, 450, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_43 :
    m9aaa_04baa_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_44 :
    m9aaa_04baa_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_45 :
    m9aaa_04baa_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_46 :
    m9aaa_04baa_odBoxOk 5
      ⟨453, 454, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_47 :
    m9aaa_04baa_odBoxOk 5
      ⟨454, 455, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_48 :
    m9aaa_04baa_odBoxOk 5
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_49 :
    m9aaa_04baa_odBoxOk 5
      ⟨456, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_50 :
    m9aaa_04baa_odBoxOk 5
      ⟨457, 458, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_51 :
    m9aaa_04baa_odBoxOk 5
      ⟨458, 459, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_52 :
    m9aaa_04baa_odBoxOk 5
      ⟨459, 460, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_53 :
    m9aaa_04baa_odBoxOk 5
      ⟨460, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_54 :
    m9aaa_04baa_odBoxOk 5
      ⟨461, 462, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_55 :
    m9aaa_04baa_odBoxOk 5
      ⟨231, 232, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_56 :
    m9aaa_04baa_odBoxOk 5
      ⟨232, 233, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_57 :
    m9aaa_04baa_odBoxOk 5
      ⟨233, 234, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_58 :
    m9aaa_04baa_odBoxOk 5
      ⟨234, 235, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_59 :
    m9aaa_04baa_odBoxOk 5
      ⟨235, 236, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_60 :
    m9aaa_04baa_odBoxOk 5
      ⟨236, 237, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_61 :
    m9aaa_04baa_odBoxOk 5
      ⟨237, 238, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_62 :
    m9aaa_04baa_odBoxOk 5
      ⟨238, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_63 :
    m9aaa_04baa_odBoxOk 5
      ⟨239, 241, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_64 :
    m9aaa_04baa_odBoxOk 5
      ⟨241, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_65 :
    m9aaa_04baa_odBoxOk 5
      ⟨243, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_66 :
    m9aaa_04baa_odBoxOk 5
      ⟨245, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_67 :
    m9aaa_04baa_odBoxOk 5
      ⟨247, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_68 :
    m9aaa_04baa_odBoxOk 5
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_69 :
    m9aaa_04baa_odBoxOk 5
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_70 :
    m9aaa_04baa_odBoxOk 5
      ⟨253, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_71 :
    m9aaa_04baa_odBoxOk 5
      ⟨255, 259, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_72 :
    m9aaa_04baa_odBoxOk 5
      ⟨259, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_73 :
    m9aaa_04baa_odBoxOk 5
      ⟨263, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_74 :
    m9aaa_04baa_odBoxOk 5
      ⟨267, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_75 :
    m9aaa_04baa_odBoxOk 5
      ⟨271, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_76 :
    m9aaa_04baa_odBoxOk 5
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_77 :
    m9aaa_04baa_odBoxOk 5
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_78 :
    m9aaa_04baa_odBoxOk 5
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_79 :
    m9aaa_04baa_odBoxOk 5
      ⟨287, 291, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_80 :
    m9aaa_04baa_odBoxOk 5
      ⟨291, 299, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_81 :
    m9aaa_04baa_odBoxOk 5
      ⟨299, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_82 :
    m9aaa_04baa_odBoxOk 5
      ⟨307, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_83 :
    m9aaa_04baa_odBoxOk 5
      ⟨315, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_84 :
    m9aaa_04baa_odBoxOk 5
      ⟨323, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_85 :
    m9aaa_04baa_odBoxOk 5
      ⟨331, 339, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_86 :
    m9aaa_04baa_odBoxOk 5
      ⟨339, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_87 :
    m9aaa_04baa_odBoxOk 5
      ⟨347, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_88 :
    m9aaa_04baa_odBoxOk 5
      ⟨355, 363, 32, 37, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_89 :
    m9aaa_04baa_odBoxOk 5
      ⟨363, 371, 32, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_90 :
    m9aaa_04baa_odBoxOk 5
      ⟨371, 379, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_91 :
    m9aaa_04baa_odBoxOk 5
      ⟨379, 387, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_92 :
    m9aaa_04baa_odBoxOk 5
      ⟨387, 395, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_93 :
    m9aaa_04baa_odBoxOk 5
      ⟨395, 403, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_94 :
    m9aaa_04baa_odBoxOk 5
      ⟨403, 411, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_95 :
    m9aaa_04baa_odBoxOk 5
      ⟨411, 427, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_96 :
    m9aaa_04baa_odBoxOk 5
      ⟨427, 443, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_97 :
    m9aaa_04baa_odBoxOk 5
      ⟨443, 459, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_98 :
    m9aaa_04baa_odBoxOk 5
      ⟨459, 475, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_99 :
    m9aaa_04baa_odBoxOk 5
      ⟨475, 491, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_100 :
    m9aaa_04baa_odBoxOk 5
      ⟨491, 507, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_101 :
    m9aaa_04baa_odBoxOk 5
      ⟨507, 523, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_102 :
    m9aaa_04baa_odBoxOk 5
      ⟨523, 539, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_103 :
    m9aaa_04baa_odBoxOk 5
      ⟨539, 555, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_104 :
    m9aaa_04baa_odBoxOk 5
      ⟨555, 571, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_105 :
    m9aaa_04baa_odBoxOk 5
      ⟨571, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_106 :
    m9aaa_04baa_odBoxOk 5
      ⟨587, 619, 32, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_107 :
    m9aaa_04baa_odBoxOk 5
      ⟨619, 651, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_108 :
    m9aaa_04baa_odBoxOk 5
      ⟨651, 683, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_109 :
    m9aaa_04baa_odBoxOk 5
      ⟨683, 715, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_110 :
    m9aaa_04baa_odBoxOk 5
      ⟨715, 747, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_111 :
    m9aaa_04baa_odBoxOk 5
      ⟨747, 779, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_112 :
    m9aaa_04baa_odBoxOk 5
      ⟨779, 811, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_113 :
    m9aaa_04baa_odBoxOk 5
      ⟨811, 843, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_114 :
    m9aaa_04baa_odBoxOk 5
      ⟨843, 907, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_115 :
    m9aaa_04baa_odBoxOk 5
      ⟨907, 971, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_116 :
    m9aaa_04baa_odBoxOk 5
      ⟨971, 1035, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_117 :
    m9aaa_04baa_odBoxOk 5
      ⟨1035, 1099, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_118 :
    m9aaa_04baa_odBoxOk 5
      ⟨1099, 1163, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_119 :
    m9aaa_04baa_odBoxOk 5
      ⟨1163, 1227, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_120 :
    m9aaa_04baa_odBoxOk 5
      ⟨1227, 1291, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_121 :
    m9aaa_04baa_odBoxOk 5
      ⟨1291, 1419, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_122 :
    m9aaa_04baa_odBoxOk 5
      ⟨1419, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 5
      48 1
      236 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 5
      48 1
      6 1 (m9aaa_04baa_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_59 <|
  hr
private theorem m9aaa_04baa_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 5
      48 1
      1227 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 5
      48 1
      236 32 (m9aaa_04baa_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_119 <|
  hr
private theorem m9aaa_04baa_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 5
      48 1
      1227 32 m9aaa_04baa_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od5_122 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_04baa_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 5
      48 1
      6 1 m9aaa_04baa_od5_boxes = true :=
  m9aaa_04baa_od5_ok_s0 <|
  m9aaa_04baa_od5_ok_s1 <|
  m9aaa_04baa_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
