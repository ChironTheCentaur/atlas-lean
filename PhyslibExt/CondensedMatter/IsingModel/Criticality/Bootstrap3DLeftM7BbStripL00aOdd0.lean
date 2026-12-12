/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00aCore

/-!
# Mixed Odd Chunk 0 for `[0.512,0.5135]x[1.35375,1.355625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `m7bbsl_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbsl_00a_od0_0 :
    m7bbsl_00a_odBoxOk 0
      ⟨24, 25, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_1 :
    m7bbsl_00a_odBoxOk 0
      ⟨25, 26, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_2 :
    m7bbsl_00a_odBoxOk 0
      ⟨26, 27, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_3 :
    m7bbsl_00a_odBoxOk 0
      ⟨27, 28, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_4 :
    m7bbsl_00a_odBoxOk 0
      ⟨28, 29, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_5 :
    m7bbsl_00a_odBoxOk 0
      ⟨29, 30, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_6 :
    m7bbsl_00a_odBoxOk 0
      ⟨15, 16, 4, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_7 :
    m7bbsl_00a_odBoxOk 0
      ⟨16, 17, 4, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_8 :
    m7bbsl_00a_odBoxOk 0
      ⟨17, 18, 4, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_9 :
    m7bbsl_00a_odBoxOk 0
      ⟨18, 19, 4, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_10 :
    m7bbsl_00a_odBoxOk 0
      ⟨38, 39, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_11 :
    m7bbsl_00a_odBoxOk 0
      ⟨39, 40, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_12 :
    m7bbsl_00a_odBoxOk 0
      ⟨40, 41, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_13 :
    m7bbsl_00a_odBoxOk 0
      ⟨41, 42, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_14 :
    m7bbsl_00a_odBoxOk 0
      ⟨42, 43, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_15 :
    m7bbsl_00a_odBoxOk 0
      ⟨43, 44, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_16 :
    m7bbsl_00a_odBoxOk 0
      ⟨44, 45, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_17 :
    m7bbsl_00a_odBoxOk 0
      ⟨45, 46, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_18 :
    m7bbsl_00a_odBoxOk 0
      ⟨46, 47, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_19 :
    m7bbsl_00a_odBoxOk 0
      ⟨47, 48, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_20 :
    m7bbsl_00a_odBoxOk 0
      ⟨48, 49, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_21 :
    m7bbsl_00a_odBoxOk 0
      ⟨49, 50, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_22 :
    m7bbsl_00a_odBoxOk 0
      ⟨50, 51, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_23 :
    m7bbsl_00a_odBoxOk 0
      ⟨102, 103, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_24 :
    m7bbsl_00a_odBoxOk 0
      ⟨103, 104, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_25 :
    m7bbsl_00a_odBoxOk 0
      ⟨104, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_26 :
    m7bbsl_00a_odBoxOk 0
      ⟨105, 106, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_27 :
    m7bbsl_00a_odBoxOk 0
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_28 :
    m7bbsl_00a_odBoxOk 0
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_29 :
    m7bbsl_00a_odBoxOk 0
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_30 :
    m7bbsl_00a_odBoxOk 0
      ⟨109, 110, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_31 :
    m7bbsl_00a_odBoxOk 0
      ⟨110, 111, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_32 :
    m7bbsl_00a_odBoxOk 0
      ⟨111, 112, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_33 :
    m7bbsl_00a_odBoxOk 0
      ⟨224, 225, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_34 :
    m7bbsl_00a_odBoxOk 0
      ⟨225, 226, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_35 :
    m7bbsl_00a_odBoxOk 0
      ⟨226, 227, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_36 :
    m7bbsl_00a_odBoxOk 0
      ⟨227, 228, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_37 :
    m7bbsl_00a_odBoxOk 0
      ⟨228, 229, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_38 :
    m7bbsl_00a_odBoxOk 0
      ⟨229, 230, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_39 :
    m7bbsl_00a_odBoxOk 0
      ⟨230, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_40 :
    m7bbsl_00a_odBoxOk 0
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_41 :
    m7bbsl_00a_odBoxOk 0
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_42 :
    m7bbsl_00a_odBoxOk 0
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_43 :
    m7bbsl_00a_odBoxOk 0
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_44 :
    m7bbsl_00a_odBoxOk 0
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_45 :
    m7bbsl_00a_odBoxOk 0
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_46 :
    m7bbsl_00a_odBoxOk 0
      ⟨237, 238, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_47 :
    m7bbsl_00a_odBoxOk 0
      ⟨238, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_48 :
    m7bbsl_00a_odBoxOk 0
      ⟨239, 241, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_49 :
    m7bbsl_00a_odBoxOk 0
      ⟨241, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_50 :
    m7bbsl_00a_odBoxOk 0
      ⟨243, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_51 :
    m7bbsl_00a_odBoxOk 0
      ⟨245, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_52 :
    m7bbsl_00a_odBoxOk 0
      ⟨247, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_53 :
    m7bbsl_00a_odBoxOk 0
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_54 :
    m7bbsl_00a_odBoxOk 0
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_55 :
    m7bbsl_00a_odBoxOk 0
      ⟨253, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_56 :
    m7bbsl_00a_odBoxOk 0
      ⟨255, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_57 :
    m7bbsl_00a_odBoxOk 0
      ⟨257, 259, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_58 :
    m7bbsl_00a_odBoxOk 0
      ⟨259, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_59 :
    m7bbsl_00a_odBoxOk 0
      ⟨263, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_60 :
    m7bbsl_00a_odBoxOk 0
      ⟨267, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_61 :
    m7bbsl_00a_odBoxOk 0
      ⟨271, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_62 :
    m7bbsl_00a_odBoxOk 0
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_63 :
    m7bbsl_00a_odBoxOk 0
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_64 :
    m7bbsl_00a_odBoxOk 0
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_65 :
    m7bbsl_00a_odBoxOk 0
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_66 :
    m7bbsl_00a_odBoxOk 0
      ⟨291, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_67 :
    m7bbsl_00a_odBoxOk 0
      ⟨295, 299, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_68 :
    m7bbsl_00a_odBoxOk 0
      ⟨299, 303, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_69 :
    m7bbsl_00a_odBoxOk 0
      ⟨303, 307, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_70 :
    m7bbsl_00a_odBoxOk 0
      ⟨307, 311, 32, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_71 :
    m7bbsl_00a_odBoxOk 0
      ⟨311, 315, 32, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_72 :
    m7bbsl_00a_odBoxOk 0
      ⟨315, 323, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_73 :
    m7bbsl_00a_odBoxOk 0
      ⟨323, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_74 :
    m7bbsl_00a_odBoxOk 0
      ⟨331, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_75 :
    m7bbsl_00a_odBoxOk 0
      ⟨339, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_76 :
    m7bbsl_00a_odBoxOk 0
      ⟨347, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_77 :
    m7bbsl_00a_odBoxOk 0
      ⟨355, 363, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_78 :
    m7bbsl_00a_odBoxOk 0
      ⟨363, 371, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_79 :
    m7bbsl_00a_odBoxOk 0
      ⟨371, 379, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_80 :
    m7bbsl_00a_odBoxOk 0
      ⟨379, 387, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_81 :
    m7bbsl_00a_odBoxOk 0
      ⟨387, 395, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_82 :
    m7bbsl_00a_odBoxOk 0
      ⟨395, 403, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_83 :
    m7bbsl_00a_odBoxOk 0
      ⟨403, 411, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_84 :
    m7bbsl_00a_odBoxOk 0
      ⟨411, 419, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_85 :
    m7bbsl_00a_odBoxOk 0
      ⟨419, 427, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_86 :
    m7bbsl_00a_odBoxOk 0
      ⟨427, 435, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_87 :
    m7bbsl_00a_odBoxOk 0
      ⟨435, 443, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_88 :
    m7bbsl_00a_odBoxOk 0
      ⟨443, 451, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_89 :
    m7bbsl_00a_odBoxOk 0
      ⟨451, 459, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_90 :
    m7bbsl_00a_odBoxOk 0
      ⟨459, 467, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_91 :
    m7bbsl_00a_odBoxOk 0
      ⟨467, 483, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_92 :
    m7bbsl_00a_odBoxOk 0
      ⟨483, 499, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_93 :
    m7bbsl_00a_odBoxOk 0
      ⟨499, 515, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_94 :
    m7bbsl_00a_odBoxOk 0
      ⟨515, 531, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_95 :
    m7bbsl_00a_odBoxOk 0
      ⟨531, 547, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_96 :
    m7bbsl_00a_odBoxOk 0
      ⟨547, 563, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_97 :
    m7bbsl_00a_odBoxOk 0
      ⟨563, 579, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_98 :
    m7bbsl_00a_odBoxOk 0
      ⟨579, 595, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_99 :
    m7bbsl_00a_odBoxOk 0
      ⟨595, 611, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_100 :
    m7bbsl_00a_odBoxOk 0
      ⟨611, 627, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_101 :
    m7bbsl_00a_odBoxOk 0
      ⟨627, 643, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_102 :
    m7bbsl_00a_odBoxOk 0
      ⟨643, 659, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_103 :
    m7bbsl_00a_odBoxOk 0
      ⟨659, 675, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_104 :
    m7bbsl_00a_odBoxOk 0
      ⟨675, 691, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_105 :
    m7bbsl_00a_odBoxOk 0
      ⟨691, 707, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_106 :
    m7bbsl_00a_odBoxOk 0
      ⟨707, 723, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_107 :
    m7bbsl_00a_odBoxOk 0
      ⟨723, 739, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_108 :
    m7bbsl_00a_odBoxOk 0
      ⟨739, 755, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_109 :
    m7bbsl_00a_odBoxOk 0
      ⟨755, 771, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_110 :
    m7bbsl_00a_odBoxOk 0
      ⟨771, 787, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_111 :
    m7bbsl_00a_odBoxOk 0
      ⟨787, 819, 32, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_112 :
    m7bbsl_00a_odBoxOk 0
      ⟨819, 851, 32, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_113 :
    m7bbsl_00a_odBoxOk 0
      ⟨851, 883, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_114 :
    m7bbsl_00a_odBoxOk 0
      ⟨883, 915, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_115 :
    m7bbsl_00a_odBoxOk 0
      ⟨915, 947, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_116 :
    m7bbsl_00a_odBoxOk 0
      ⟨947, 979, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_117 :
    m7bbsl_00a_odBoxOk 0
      ⟨979, 1011, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_118 :
    m7bbsl_00a_odBoxOk 0
      ⟨1011, 1043, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_119 :
    m7bbsl_00a_odBoxOk 0
      ⟨1043, 1075, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_120 :
    m7bbsl_00a_odBoxOk 0
      ⟨1075, 1107, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_121 :
    m7bbsl_00a_odBoxOk 0
      ⟨1107, 1139, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_122 :
    m7bbsl_00a_odBoxOk 0
      ⟨1139, 1171, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_123 :
    m7bbsl_00a_odBoxOk 0
      ⟨1171, 1203, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_124 :
    m7bbsl_00a_odBoxOk 0
      ⟨1203, 1235, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_125 :
    m7bbsl_00a_odBoxOk 0
      ⟨1235, 1267, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_126 :
    m7bbsl_00a_odBoxOk 0
      ⟨1267, 1299, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_127 :
    m7bbsl_00a_odBoxOk 0
      ⟨1299, 1331, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_128 :
    m7bbsl_00a_odBoxOk 0
      ⟨1331, 1363, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_129 :
    m7bbsl_00a_odBoxOk 0
      ⟨1363, 1427, 32, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_130 :
    m7bbsl_00a_odBoxOk 0
      ⟨2854, 2963, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_131 :
    m7bbsl_00a_odBoxOk 0
      ⟨2963, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00a_od0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 0
      48 1
      267 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 0
      48 1
      3 1 (m7bbsl_00a_od0_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_59 <|
  hr
private theorem m7bbsl_00a_od0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 0
      48 1
      1075 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 0
      48 1
      267 32 (m7bbsl_00a_od0_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_119 <|
  hr
private theorem m7bbsl_00a_od0_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 0
      48 1
      1075 32 m7bbsl_00a_od0_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00a_od0_131 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbsl_00a_od0_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00a_pPos m7bbsl_00a_pNeg m7bbsl_00a_pPosCol m7bbsl_00a_pNegCol
      4096 4108 10830 10845 8000 0
      48 1
      3 1 m7bbsl_00a_od0_boxes = true :=
  m7bbsl_00a_od0_ok_s0 <|
  m7bbsl_00a_od0_ok_s1 <|
  m7bbsl_00a_od0_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
