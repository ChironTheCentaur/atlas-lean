/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U00Core

/-!
# Mixed Odd Chunk 0 for `[0.515,0.516]x[1.385,1.3855]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `m9t01u_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t01u_00_od0_0 :
    m9t01u_00_odBoxOk 0
      ⟨24, 25, 8, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_1 :
    m9t01u_00_odBoxOk 0
      ⟨25, 26, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_2 :
    m9t01u_00_odBoxOk 0
      ⟨26, 27, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_3 :
    m9t01u_00_odBoxOk 0
      ⟨27, 28, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_4 :
    m9t01u_00_odBoxOk 0
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_5 :
    m9t01u_00_odBoxOk 0
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_6 :
    m9t01u_00_odBoxOk 0
      ⟨30, 31, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_7 :
    m9t01u_00_odBoxOk 0
      ⟨31, 32, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_8 :
    m9t01u_00_odBoxOk 0
      ⟨32, 33, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_9 :
    m9t01u_00_odBoxOk 0
      ⟨33, 34, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_10 :
    m9t01u_00_odBoxOk 0
      ⟨34, 35, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_11 :
    m9t01u_00_odBoxOk 0
      ⟨35, 36, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_12 :
    m9t01u_00_odBoxOk 0
      ⟨36, 37, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_13 :
    m9t01u_00_odBoxOk 0
      ⟨37, 38, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_14 :
    m9t01u_00_odBoxOk 0
      ⟨38, 39, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_15 :
    m9t01u_00_odBoxOk 0
      ⟨39, 40, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_16 :
    m9t01u_00_odBoxOk 0
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_17 :
    m9t01u_00_odBoxOk 0
      ⟨41, 42, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_18 :
    m9t01u_00_odBoxOk 0
      ⟨42, 43, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_19 :
    m9t01u_00_odBoxOk 0
      ⟨43, 44, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_20 :
    m9t01u_00_odBoxOk 0
      ⟨44, 45, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_21 :
    m9t01u_00_odBoxOk 0
      ⟨45, 46, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_22 :
    m9t01u_00_odBoxOk 0
      ⟨46, 47, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_23 :
    m9t01u_00_odBoxOk 0
      ⟨47, 48, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_24 :
    m9t01u_00_odBoxOk 0
      ⟨48, 49, 8, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_25 :
    m9t01u_00_odBoxOk 0
      ⟨98, 99, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_26 :
    m9t01u_00_odBoxOk 0
      ⟨99, 100, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_27 :
    m9t01u_00_odBoxOk 0
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_28 :
    m9t01u_00_odBoxOk 0
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_29 :
    m9t01u_00_odBoxOk 0
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_30 :
    m9t01u_00_odBoxOk 0
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_31 :
    m9t01u_00_odBoxOk 0
      ⟨104, 105, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_32 :
    m9t01u_00_odBoxOk 0
      ⟨105, 106, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_33 :
    m9t01u_00_odBoxOk 0
      ⟨106, 107, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_34 :
    m9t01u_00_odBoxOk 0
      ⟨214, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_35 :
    m9t01u_00_odBoxOk 0
      ⟨215, 216, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_36 :
    m9t01u_00_odBoxOk 0
      ⟨216, 217, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_37 :
    m9t01u_00_odBoxOk 0
      ⟨217, 218, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_38 :
    m9t01u_00_odBoxOk 0
      ⟨218, 219, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_39 :
    m9t01u_00_odBoxOk 0
      ⟨219, 220, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_40 :
    m9t01u_00_odBoxOk 0
      ⟨220, 221, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_41 :
    m9t01u_00_odBoxOk 0
      ⟨442, 443, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_42 :
    m9t01u_00_odBoxOk 0
      ⟨443, 444, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_43 :
    m9t01u_00_odBoxOk 0
      ⟨444, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_44 :
    m9t01u_00_odBoxOk 0
      ⟨445, 446, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_45 :
    m9t01u_00_odBoxOk 0
      ⟨446, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_46 :
    m9t01u_00_odBoxOk 0
      ⟨447, 448, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_47 :
    m9t01u_00_odBoxOk 0
      ⟨448, 449, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_48 :
    m9t01u_00_odBoxOk 0
      ⟨449, 450, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_49 :
    m9t01u_00_odBoxOk 0
      ⟨225, 226, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_50 :
    m9t01u_00_odBoxOk 0
      ⟨226, 227, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_51 :
    m9t01u_00_odBoxOk 0
      ⟨227, 228, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_52 :
    m9t01u_00_odBoxOk 0
      ⟨228, 229, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_53 :
    m9t01u_00_odBoxOk 0
      ⟨229, 230, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_54 :
    m9t01u_00_odBoxOk 0
      ⟨230, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_55 :
    m9t01u_00_odBoxOk 0
      ⟨231, 233, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_56 :
    m9t01u_00_odBoxOk 0
      ⟨233, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_57 :
    m9t01u_00_odBoxOk 0
      ⟨235, 237, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_58 :
    m9t01u_00_odBoxOk 0
      ⟨237, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_59 :
    m9t01u_00_odBoxOk 0
      ⟨239, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_60 :
    m9t01u_00_odBoxOk 0
      ⟨241, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_61 :
    m9t01u_00_odBoxOk 0
      ⟨243, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_62 :
    m9t01u_00_odBoxOk 0
      ⟨245, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_63 :
    m9t01u_00_odBoxOk 0
      ⟨247, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_64 :
    m9t01u_00_odBoxOk 0
      ⟨251, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_65 :
    m9t01u_00_odBoxOk 0
      ⟨255, 259, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_66 :
    m9t01u_00_odBoxOk 0
      ⟨259, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_67 :
    m9t01u_00_odBoxOk 0
      ⟨263, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_68 :
    m9t01u_00_odBoxOk 0
      ⟨267, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_69 :
    m9t01u_00_odBoxOk 0
      ⟨271, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_70 :
    m9t01u_00_odBoxOk 0
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_71 :
    m9t01u_00_odBoxOk 0
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_72 :
    m9t01u_00_odBoxOk 0
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_73 :
    m9t01u_00_odBoxOk 0
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_74 :
    m9t01u_00_odBoxOk 0
      ⟨291, 299, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_75 :
    m9t01u_00_odBoxOk 0
      ⟨299, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_76 :
    m9t01u_00_odBoxOk 0
      ⟨307, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_77 :
    m9t01u_00_odBoxOk 0
      ⟨315, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_78 :
    m9t01u_00_odBoxOk 0
      ⟨323, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_79 :
    m9t01u_00_odBoxOk 0
      ⟨331, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_80 :
    m9t01u_00_odBoxOk 0
      ⟨339, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_81 :
    m9t01u_00_odBoxOk 0
      ⟨347, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_82 :
    m9t01u_00_odBoxOk 0
      ⟨355, 363, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_83 :
    m9t01u_00_odBoxOk 0
      ⟨363, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_84 :
    m9t01u_00_odBoxOk 0
      ⟨371, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_85 :
    m9t01u_00_odBoxOk 0
      ⟨379, 387, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_86 :
    m9t01u_00_odBoxOk 0
      ⟨387, 395, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_87 :
    m9t01u_00_odBoxOk 0
      ⟨395, 403, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_88 :
    m9t01u_00_odBoxOk 0
      ⟨403, 411, 32, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_89 :
    m9t01u_00_odBoxOk 0
      ⟨411, 427, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_90 :
    m9t01u_00_odBoxOk 0
      ⟨427, 443, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_91 :
    m9t01u_00_odBoxOk 0
      ⟨443, 459, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_92 :
    m9t01u_00_odBoxOk 0
      ⟨459, 475, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_93 :
    m9t01u_00_odBoxOk 0
      ⟨475, 491, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_94 :
    m9t01u_00_odBoxOk 0
      ⟨491, 507, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_95 :
    m9t01u_00_odBoxOk 0
      ⟨507, 523, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_96 :
    m9t01u_00_odBoxOk 0
      ⟨523, 539, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_97 :
    m9t01u_00_odBoxOk 0
      ⟨539, 555, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_98 :
    m9t01u_00_odBoxOk 0
      ⟨555, 571, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_99 :
    m9t01u_00_odBoxOk 0
      ⟨571, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_100 :
    m9t01u_00_odBoxOk 0
      ⟨587, 603, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_101 :
    m9t01u_00_odBoxOk 0
      ⟨603, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_102 :
    m9t01u_00_odBoxOk 0
      ⟨619, 635, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_103 :
    m9t01u_00_odBoxOk 0
      ⟨635, 651, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_104 :
    m9t01u_00_odBoxOk 0
      ⟨651, 683, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_105 :
    m9t01u_00_odBoxOk 0
      ⟨683, 715, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_106 :
    m9t01u_00_odBoxOk 0
      ⟨715, 747, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_107 :
    m9t01u_00_odBoxOk 0
      ⟨747, 779, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_108 :
    m9t01u_00_odBoxOk 0
      ⟨779, 811, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_109 :
    m9t01u_00_odBoxOk 0
      ⟨811, 843, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_110 :
    m9t01u_00_odBoxOk 0
      ⟨843, 875, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_111 :
    m9t01u_00_odBoxOk 0
      ⟨875, 907, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_112 :
    m9t01u_00_odBoxOk 0
      ⟨907, 939, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_113 :
    m9t01u_00_odBoxOk 0
      ⟨939, 971, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_114 :
    m9t01u_00_odBoxOk 0
      ⟨971, 1003, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_115 :
    m9t01u_00_odBoxOk 0
      ⟨1003, 1035, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_116 :
    m9t01u_00_odBoxOk 0
      ⟨1035, 1067, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_117 :
    m9t01u_00_odBoxOk 0
      ⟨1067, 1131, 32, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_118 :
    m9t01u_00_odBoxOk 0
      ⟨1131, 1195, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_119 :
    m9t01u_00_odBoxOk 0
      ⟨1195, 1259, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_120 :
    m9t01u_00_odBoxOk 0
      ⟨1259, 1323, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_121 :
    m9t01u_00_odBoxOk 0
      ⟨1323, 1387, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_122 :
    m9t01u_00_odBoxOk 0
      ⟨1387, 1451, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_123 :
    m9t01u_00_odBoxOk 0
      ⟨1451, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_00_od0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_00_pPos m9t01u_00_pNeg m9t01u_00_pPosCol m9t01u_00_pNegCol
      1030 1032 2770 2771 2000 0
      48 1
      241 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_00_pPos m9t01u_00_pNeg m9t01u_00_pPosCol m9t01u_00_pNegCol
      1030 1032 2770 2771 2000 0
      48 1
      3 1 (m9t01u_00_od0_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_59 <|
  hr
private theorem m9t01u_00_od0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_00_pPos m9t01u_00_pNeg m9t01u_00_pPosCol m9t01u_00_pNegCol
      1030 1032 2770 2771 2000 0
      48 1
      1259 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_00_pPos m9t01u_00_pNeg m9t01u_00_pPosCol m9t01u_00_pNegCol
      1030 1032 2770 2771 2000 0
      48 1
      241 32 (m9t01u_00_od0_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_119 <|
  hr
private theorem m9t01u_00_od0_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_00_pPos m9t01u_00_pNeg m9t01u_00_pPosCol m9t01u_00_pNegCol
      1030 1032 2770 2771 2000 0
      48 1
      1259 32 m9t01u_00_od0_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_00_od0_123 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t01u_00_od0_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_00_pPos m9t01u_00_pNeg m9t01u_00_pPosCol m9t01u_00_pNegCol
      1030 1032 2770 2771 2000 0
      48 1
      3 1 m9t01u_00_od0_boxes = true :=
  m9t01u_00_od0_ok_s0 <|
  m9t01u_00_od0_ok_s1 <|
  m9t01u_00_od0_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
