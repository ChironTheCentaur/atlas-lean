/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0500aaaabCore

/-!
# Mixed Odd Chunk 1 for `[0.515,0.515125]x[1.392125,1.39225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9t05_00aaaab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_00aaaab_od1_0 :
    m9t05_00aaaab_odBoxOk 1
      ⟨32, 33, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_1 :
    m9t05_00aaaab_odBoxOk 1
      ⟨33, 34, 16, 46, 11, 3, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_2 :
    m9t05_00aaaab_odBoxOk 1
      ⟨34, 35, 16, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_3 :
    m9t05_00aaaab_odBoxOk 1
      ⟨35, 37, 16, 46, 11, 3, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_4 :
    m9t05_00aaaab_odBoxOk 1
      ⟨37, 39, 16, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_5 :
    m9t05_00aaaab_odBoxOk 1
      ⟨39, 41, 16, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_6 :
    m9t05_00aaaab_odBoxOk 1
      ⟨41, 42, 16, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_7 :
    m9t05_00aaaab_odBoxOk 1
      ⟨42, 43, 16, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_8 :
    m9t05_00aaaab_odBoxOk 1
      ⟨43, 44, 16, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_9 :
    m9t05_00aaaab_odBoxOk 1
      ⟨22, 23, 8, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_10 :
    m9t05_00aaaab_odBoxOk 1
      ⟨23, 24, 8, 46, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_11 :
    m9t05_00aaaab_odBoxOk 1
      ⟨24, 25, 8, 45, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_12 :
    m9t05_00aaaab_odBoxOk 1
      ⟨25, 26, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_13 :
    m9t05_00aaaab_odBoxOk 1
      ⟨26, 27, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_14 :
    m9t05_00aaaab_odBoxOk 1
      ⟨27, 28, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_15 :
    m9t05_00aaaab_odBoxOk 1
      ⟨28, 29, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_16 :
    m9t05_00aaaab_odBoxOk 1
      ⟨29, 30, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_17 :
    m9t05_00aaaab_odBoxOk 1
      ⟨30, 31, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_18 :
    m9t05_00aaaab_odBoxOk 1
      ⟨31, 32, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_19 :
    m9t05_00aaaab_odBoxOk 1
      ⟨32, 33, 8, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_20 :
    m9t05_00aaaab_odBoxOk 1
      ⟨33, 34, 8, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_21 :
    m9t05_00aaaab_odBoxOk 1
      ⟨34, 35, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_22 :
    m9t05_00aaaab_odBoxOk 1
      ⟨35, 36, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_23 :
    m9t05_00aaaab_odBoxOk 1
      ⟨36, 37, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_24 :
    m9t05_00aaaab_odBoxOk 1
      ⟨37, 38, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_25 :
    m9t05_00aaaab_odBoxOk 1
      ⟨38, 39, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_26 :
    m9t05_00aaaab_odBoxOk 1
      ⟨39, 40, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_27 :
    m9t05_00aaaab_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_28 :
    m9t05_00aaaab_odBoxOk 1
      ⟨41, 42, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_29 :
    m9t05_00aaaab_odBoxOk 1
      ⟨21, 22, 4, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_30 :
    m9t05_00aaaab_odBoxOk 1
      ⟨22, 23, 4, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_31 :
    m9t05_00aaaab_odBoxOk 1
      ⟨23, 24, 4, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_32 :
    m9t05_00aaaab_odBoxOk 1
      ⟨24, 25, 4, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_33 :
    m9t05_00aaaab_odBoxOk 1
      ⟨25, 26, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_34 :
    m9t05_00aaaab_odBoxOk 1
      ⟨26, 27, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_35 :
    m9t05_00aaaab_odBoxOk 1
      ⟨27, 28, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_36 :
    m9t05_00aaaab_odBoxOk 1
      ⟨28, 29, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_37 :
    m9t05_00aaaab_odBoxOk 1
      ⟨29, 30, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_38 :
    m9t05_00aaaab_odBoxOk 1
      ⟨30, 31, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_39 :
    m9t05_00aaaab_odBoxOk 1
      ⟨31, 32, 4, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_40 :
    m9t05_00aaaab_odBoxOk 1
      ⟨32, 33, 4, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_41 :
    m9t05_00aaaab_odBoxOk 1
      ⟨33, 34, 4, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_42 :
    m9t05_00aaaab_odBoxOk 1
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_43 :
    m9t05_00aaaab_odBoxOk 1
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_44 :
    m9t05_00aaaab_odBoxOk 1
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_45 :
    m9t05_00aaaab_odBoxOk 1
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_46 :
    m9t05_00aaaab_odBoxOk 1
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_47 :
    m9t05_00aaaab_odBoxOk 1
      ⟨73, 74, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_48 :
    m9t05_00aaaab_odBoxOk 1
      ⟨74, 75, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_49 :
    m9t05_00aaaab_odBoxOk 1
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_50 :
    m9t05_00aaaab_odBoxOk 1
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_51 :
    m9t05_00aaaab_odBoxOk 1
      ⟨77, 78, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_52 :
    m9t05_00aaaab_odBoxOk 1
      ⟨78, 79, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_53 :
    m9t05_00aaaab_odBoxOk 1
      ⟨158, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_54 :
    m9t05_00aaaab_odBoxOk 1
      ⟨159, 160, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_55 :
    m9t05_00aaaab_odBoxOk 1
      ⟨160, 161, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_56 :
    m9t05_00aaaab_odBoxOk 1
      ⟨161, 162, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_57 :
    m9t05_00aaaab_odBoxOk 1
      ⟨162, 163, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_58 :
    m9t05_00aaaab_odBoxOk 1
      ⟨163, 164, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_59 :
    m9t05_00aaaab_odBoxOk 1
      ⟨164, 165, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_60 :
    m9t05_00aaaab_odBoxOk 1
      ⟨165, 166, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_61 :
    m9t05_00aaaab_odBoxOk 1
      ⟨166, 167, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_62 :
    m9t05_00aaaab_odBoxOk 1
      ⟨167, 168, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_63 :
    m9t05_00aaaab_odBoxOk 1
      ⟨168, 169, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_64 :
    m9t05_00aaaab_odBoxOk 1
      ⟨169, 170, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_65 :
    m9t05_00aaaab_odBoxOk 1
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_66 :
    m9t05_00aaaab_odBoxOk 1
      ⟨171, 173, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_67 :
    m9t05_00aaaab_odBoxOk 1
      ⟨173, 175, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_68 :
    m9t05_00aaaab_odBoxOk 1
      ⟨175, 177, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_69 :
    m9t05_00aaaab_odBoxOk 1
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_70 :
    m9t05_00aaaab_odBoxOk 1
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_71 :
    m9t05_00aaaab_odBoxOk 1
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_72 :
    m9t05_00aaaab_odBoxOk 1
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_73 :
    m9t05_00aaaab_odBoxOk 1
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_74 :
    m9t05_00aaaab_odBoxOk 1
      ⟨187, 191, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_75 :
    m9t05_00aaaab_odBoxOk 1
      ⟨191, 195, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_76 :
    m9t05_00aaaab_odBoxOk 1
      ⟨195, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_77 :
    m9t05_00aaaab_odBoxOk 1
      ⟨199, 203, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_78 :
    m9t05_00aaaab_odBoxOk 1
      ⟨203, 207, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_79 :
    m9t05_00aaaab_odBoxOk 1
      ⟨207, 211, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_80 :
    m9t05_00aaaab_odBoxOk 1
      ⟨211, 215, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_81 :
    m9t05_00aaaab_odBoxOk 1
      ⟨215, 219, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_82 :
    m9t05_00aaaab_odBoxOk 1
      ⟨219, 227, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_83 :
    m9t05_00aaaab_odBoxOk 1
      ⟨227, 235, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_84 :
    m9t05_00aaaab_odBoxOk 1
      ⟨235, 243, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_85 :
    m9t05_00aaaab_odBoxOk 1
      ⟨243, 251, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_86 :
    m9t05_00aaaab_odBoxOk 1
      ⟨251, 259, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_87 :
    m9t05_00aaaab_odBoxOk 1
      ⟨259, 267, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_88 :
    m9t05_00aaaab_odBoxOk 1
      ⟨267, 275, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_89 :
    m9t05_00aaaab_odBoxOk 1
      ⟨275, 283, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_90 :
    m9t05_00aaaab_odBoxOk 1
      ⟨283, 291, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_91 :
    m9t05_00aaaab_odBoxOk 1
      ⟨291, 299, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_92 :
    m9t05_00aaaab_odBoxOk 1
      ⟨299, 315, 16, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_93 :
    m9t05_00aaaab_odBoxOk 1
      ⟨315, 331, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_94 :
    m9t05_00aaaab_odBoxOk 1
      ⟨331, 347, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_95 :
    m9t05_00aaaab_odBoxOk 1
      ⟨347, 363, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_96 :
    m9t05_00aaaab_odBoxOk 1
      ⟨363, 379, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_97 :
    m9t05_00aaaab_odBoxOk 1
      ⟨379, 395, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_98 :
    m9t05_00aaaab_odBoxOk 1
      ⟨395, 411, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_99 :
    m9t05_00aaaab_odBoxOk 1
      ⟨411, 427, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_100 :
    m9t05_00aaaab_odBoxOk 1
      ⟨427, 443, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_101 :
    m9t05_00aaaab_odBoxOk 1
      ⟨443, 459, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_102 :
    m9t05_00aaaab_odBoxOk 1
      ⟨459, 491, 16, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_103 :
    m9t05_00aaaab_odBoxOk 1
      ⟨491, 523, 16, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_104 :
    m9t05_00aaaab_odBoxOk 1
      ⟨523, 555, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_105 :
    m9t05_00aaaab_odBoxOk 1
      ⟨555, 587, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_106 :
    m9t05_00aaaab_odBoxOk 1
      ⟨587, 619, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_107 :
    m9t05_00aaaab_odBoxOk 1
      ⟨619, 651, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_108 :
    m9t05_00aaaab_odBoxOk 1
      ⟨651, 683, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_109 :
    m9t05_00aaaab_odBoxOk 1
      ⟨683, 715, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_110 :
    m9t05_00aaaab_odBoxOk 1
      ⟨715, 768, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 1
      48 1
      165 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 1
      48 1
      2 1 (m9t05_00aaaab_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_59 <|
  hr
private theorem m9t05_00aaaab_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 1
      48 1
      165 16 m9t05_00aaaab_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od1_110 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t05_00aaaab_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 1
      48 1
      2 1 m9t05_00aaaab_od1_boxes = true :=
  m9t05_00aaaab_od1_ok_s0 <|
  m9t05_00aaaab_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
