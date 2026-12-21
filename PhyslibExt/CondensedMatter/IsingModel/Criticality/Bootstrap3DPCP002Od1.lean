/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP002Core

/-!
# Parent Odd Continuum Chunk 1 for `[103/200,517/1000]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp002_od1_s0_0 :
    pcp002_odBoxOk 1
      ⟨32, 33, 16, 46, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_1 :
    pcp002_odBoxOk 1
      ⟨33, 34, 16, 46, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_2 :
    pcp002_odBoxOk 1
      ⟨34, 35, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_3 :
    pcp002_odBoxOk 1
      ⟨35, 36, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_4 :
    pcp002_odBoxOk 1
      ⟨36, 37, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_5 :
    pcp002_odBoxOk 1
      ⟨37, 38, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_6 :
    pcp002_odBoxOk 1
      ⟨38, 39, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_7 :
    pcp002_odBoxOk 1
      ⟨39, 41, 16, 46, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_8 :
    pcp002_odBoxOk 1
      ⟨41, 42, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_9 :
    pcp002_odBoxOk 1
      ⟨42, 43, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_10 :
    pcp002_odBoxOk 1
      ⟨43, 44, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_11 :
    pcp002_odBoxOk 1
      ⟨44, 45, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_12 :
    pcp002_odBoxOk 1
      ⟨45, 46, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_13 :
    pcp002_odBoxOk 1
      ⟨46, 47, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_14 :
    pcp002_odBoxOk 1
      ⟨47, 48, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_15 :
    pcp002_odBoxOk 1
      ⟨48, 49, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_16 :
    pcp002_odBoxOk 1
      ⟨49, 50, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_17 :
    pcp002_odBoxOk 1
      ⟨25, 26, 8, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_18 :
    pcp002_odBoxOk 1
      ⟨26, 27, 8, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_19 :
    pcp002_odBoxOk 1
      ⟨27, 28, 8, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_20 :
    pcp002_odBoxOk 1
      ⟨28, 29, 8, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_21 :
    pcp002_odBoxOk 1
      ⟨29, 30, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_22 :
    pcp002_odBoxOk 1
      ⟨30, 31, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_23 :
    pcp002_odBoxOk 1
      ⟨31, 32, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_24 :
    pcp002_odBoxOk 1
      ⟨32, 33, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_25 :
    pcp002_odBoxOk 1
      ⟨33, 34, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_26 :
    pcp002_odBoxOk 1
      ⟨34, 35, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_27 :
    pcp002_odBoxOk 1
      ⟨35, 36, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_28 :
    pcp002_odBoxOk 1
      ⟨36, 37, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_29 :
    pcp002_odBoxOk 1
      ⟨37, 38, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_30 :
    pcp002_odBoxOk 1
      ⟨38, 39, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_31 :
    pcp002_odBoxOk 1
      ⟨39, 40, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_32 :
    pcp002_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_33 :
    pcp002_odBoxOk 1
      ⟨41, 42, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_34 :
    pcp002_odBoxOk 1
      ⟨42, 43, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_35 :
    pcp002_odBoxOk 1
      ⟨43, 44, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_36 :
    pcp002_odBoxOk 1
      ⟨22, 23, 4, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_37 :
    pcp002_odBoxOk 1
      ⟨23, 24, 4, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_38 :
    pcp002_odBoxOk 1
      ⟨24, 25, 4, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_39 :
    pcp002_odBoxOk 1
      ⟨25, 26, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_40 :
    pcp002_odBoxOk 1
      ⟨26, 27, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_41 :
    pcp002_odBoxOk 1
      ⟨27, 28, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_42 :
    pcp002_odBoxOk 1
      ⟨28, 29, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_43 :
    pcp002_odBoxOk 1
      ⟨29, 30, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_44 :
    pcp002_odBoxOk 1
      ⟨30, 31, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_45 :
    pcp002_odBoxOk 1
      ⟨31, 32, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_46 :
    pcp002_odBoxOk 1
      ⟨32, 33, 4, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_47 :
    pcp002_odBoxOk 1
      ⟨33, 34, 4, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_48 :
    pcp002_odBoxOk 1
      ⟨34, 35, 4, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_49 :
    pcp002_odBoxOk 1
      ⟨35, 36, 4, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_50 :
    pcp002_odBoxOk 1
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_51 :
    pcp002_odBoxOk 1
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_52 :
    pcp002_odBoxOk 1
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_53 :
    pcp002_odBoxOk 1
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_54 :
    pcp002_odBoxOk 1
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_55 :
    pcp002_odBoxOk 1
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_56 :
    pcp002_odBoxOk 1
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_57 :
    pcp002_odBoxOk 1
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_58 :
    pcp002_odBoxOk 1
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_59 :
    pcp002_odBoxOk 1
      ⟨81, 82, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_60 :
    pcp002_odBoxOk 1
      ⟨82, 83, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_61 :
    pcp002_odBoxOk 1
      ⟨83, 84, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_62 :
    pcp002_odBoxOk 1
      ⟨84, 85, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_63 :
    pcp002_odBoxOk 1
      ⟨85, 86, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_64 :
    pcp002_odBoxOk 1
      ⟨86, 87, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_65 :
    pcp002_odBoxOk 1
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_66 :
    pcp002_odBoxOk 1
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_67 :
    pcp002_odBoxOk 1
      ⟨176, 177, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_68 :
    pcp002_odBoxOk 1
      ⟨177, 178, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_69 :
    pcp002_odBoxOk 1
      ⟨178, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_70 :
    pcp002_odBoxOk 1
      ⟨179, 180, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_71 :
    pcp002_odBoxOk 1
      ⟨180, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_72 :
    pcp002_odBoxOk 1
      ⟨181, 182, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_73 :
    pcp002_odBoxOk 1
      ⟨182, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_74 :
    pcp002_odBoxOk 1
      ⟨183, 184, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_75 :
    pcp002_odBoxOk 1
      ⟨184, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_76 :
    pcp002_odBoxOk 1
      ⟨185, 186, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_77 :
    pcp002_odBoxOk 1
      ⟨186, 187, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_78 :
    pcp002_odBoxOk 1
      ⟨187, 188, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_79 :
    pcp002_odBoxOk 1
      ⟨188, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_80 :
    pcp002_odBoxOk 1
      ⟨189, 190, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_81 :
    pcp002_odBoxOk 1
      ⟨190, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_82 :
    pcp002_odBoxOk 1
      ⟨191, 193, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_83 :
    pcp002_odBoxOk 1
      ⟨193, 195, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_84 :
    pcp002_odBoxOk 1
      ⟨195, 197, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_85 :
    pcp002_odBoxOk 1
      ⟨197, 199, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_86 :
    pcp002_odBoxOk 1
      ⟨199, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_87 :
    pcp002_odBoxOk 1
      ⟨201, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_88 :
    pcp002_odBoxOk 1
      ⟨203, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_89 :
    pcp002_odBoxOk 1
      ⟨205, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_90 :
    pcp002_odBoxOk 1
      ⟨207, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_91 :
    pcp002_odBoxOk 1
      ⟨209, 211, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_92 :
    pcp002_odBoxOk 1
      ⟨211, 213, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_93 :
    pcp002_odBoxOk 1
      ⟨213, 217, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_94 :
    pcp002_odBoxOk 1
      ⟨217, 221, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_95 :
    pcp002_odBoxOk 1
      ⟨221, 225, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_96 :
    pcp002_odBoxOk 1
      ⟨225, 229, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_97 :
    pcp002_odBoxOk 1
      ⟨229, 233, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_98 :
    pcp002_odBoxOk 1
      ⟨233, 237, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_99 :
    pcp002_odBoxOk 1
      ⟨237, 241, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_100 :
    pcp002_odBoxOk 1
      ⟨241, 245, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_101 :
    pcp002_odBoxOk 1
      ⟨245, 249, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_102 :
    pcp002_odBoxOk 1
      ⟨249, 253, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_103 :
    pcp002_odBoxOk 1
      ⟨253, 257, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_104 :
    pcp002_odBoxOk 1
      ⟨257, 261, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_105 :
    pcp002_odBoxOk 1
      ⟨261, 269, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_106 :
    pcp002_odBoxOk 1
      ⟨269, 277, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_107 :
    pcp002_odBoxOk 1
      ⟨277, 285, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_108 :
    pcp002_odBoxOk 1
      ⟨285, 293, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_109 :
    pcp002_odBoxOk 1
      ⟨293, 301, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_110 :
    pcp002_odBoxOk 1
      ⟨301, 309, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_111 :
    pcp002_odBoxOk 1
      ⟨309, 317, 16, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_112 :
    pcp002_odBoxOk 1
      ⟨317, 325, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_113 :
    pcp002_odBoxOk 1
      ⟨325, 333, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_114 :
    pcp002_odBoxOk 1
      ⟨333, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_115 :
    pcp002_odBoxOk 1
      ⟨341, 349, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_116 :
    pcp002_odBoxOk 1
      ⟨349, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_117 :
    pcp002_odBoxOk 1
      ⟨357, 365, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_118 :
    pcp002_odBoxOk 1
      ⟨365, 381, 16, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_119 :
    pcp002_odBoxOk 1
      ⟨381, 397, 16, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_120 :
    pcp002_odBoxOk 1
      ⟨397, 413, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_121 :
    pcp002_odBoxOk 1
      ⟨413, 429, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_122 :
    pcp002_odBoxOk 1
      ⟨429, 445, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_123 :
    pcp002_odBoxOk 1
      ⟨445, 461, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_124 :
    pcp002_odBoxOk 1
      ⟨461, 477, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_125 :
    pcp002_odBoxOk 1
      ⟨477, 493, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_126 :
    pcp002_odBoxOk 1
      ⟨493, 509, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_127 :
    pcp002_odBoxOk 1
      ⟨509, 525, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_128 :
    pcp002_odBoxOk 1
      ⟨525, 541, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_129 :
    pcp002_odBoxOk 1
      ⟨541, 557, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_130 :
    pcp002_odBoxOk 1
      ⟨557, 573, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_131 :
    pcp002_odBoxOk 1
      ⟨573, 605, 16, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_132 :
    pcp002_odBoxOk 1
      ⟨605, 637, 16, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_133 :
    pcp002_odBoxOk 1
      ⟨637, 669, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_134 :
    pcp002_odBoxOk 1
      ⟨669, 701, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_135 :
    pcp002_odBoxOk 1
      ⟨701, 733, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od1_s0_136 :
    pcp002_odBoxOk 1
      ⟨733, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp002_od1_s0_boxes_c0 : List OddFastBox :=
  [⟨32, 33, 16, 46, 14, 1, true⟩, ⟨33, 34, 16, 46, 12, 1, true⟩, ⟨34, 35, 16, 46, 11, 1, true⟩,
   ⟨35, 36, 16, 46, 10, 1, true⟩, ⟨36, 37, 16, 46, 10, 1, true⟩, ⟨37, 38, 16, 46, 10, 1, true⟩,
   ⟨38, 39, 16, 46, 10, 1, true⟩, ⟨39, 41, 16, 46, 12, 4, true⟩, ⟨41, 42, 16, 46, 10, 1, false⟩,
   ⟨42, 43, 16, 46, 10, 1, false⟩, ⟨43, 44, 16, 46, 9, 1, false⟩, ⟨44, 45, 16, 46, 9, 1, false⟩,
   ⟨45, 46, 16, 46, 9, 1, false⟩, ⟨46, 47, 16, 46, 9, 1, false⟩, ⟨47, 48, 16, 46, 9, 1, false⟩,
   ⟨48, 49, 16, 45, 9, 1, false⟩, ⟨49, 50, 16, 45, 9, 1, false⟩, ⟨25, 26, 8, 45, 11, 1, false⟩,
   ⟨26, 27, 8, 45, 10, 1, false⟩, ⟨27, 28, 8, 45, 10, 1, false⟩, ⟨28, 29, 8, 45, 10, 1, false⟩,
   ⟨29, 30, 8, 45, 9, 1, false⟩, ⟨30, 31, 8, 45, 9, 1, false⟩, ⟨31, 32, 8, 45, 9, 1, false⟩,
   ⟨32, 33, 8, 44, 9, 1, false⟩, ⟨33, 34, 8, 44, 9, 1, false⟩, ⟨34, 35, 8, 44, 9, 1, false⟩,
   ⟨35, 36, 8, 44, 8, 1, false⟩, ⟨36, 37, 8, 44, 8, 1, false⟩, ⟨37, 38, 8, 44, 8, 1, false⟩,
   ⟨38, 39, 8, 44, 8, 1, false⟩, ⟨39, 40, 8, 44, 8, 1, false⟩, ⟨40, 41, 8, 43, 8, 1, false⟩,
   ⟨41, 42, 8, 43, 8, 1, false⟩, ⟨42, 43, 8, 43, 7, 1, false⟩, ⟨43, 44, 8, 43, 7, 1, false⟩,
   ⟨22, 23, 4, 43, 10, 1, false⟩, ⟨23, 24, 4, 43, 9, 1, false⟩, ⟨24, 25, 4, 42, 9, 1, false⟩,
   ⟨25, 26, 4, 42, 8, 1, false⟩, ⟨26, 27, 4, 42, 8, 1, false⟩, ⟨27, 28, 4, 42, 8, 1, false⟩,
   ⟨28, 29, 4, 41, 8, 1, false⟩, ⟨29, 30, 4, 41, 8, 1, false⟩, ⟨30, 31, 4, 41, 8, 1, false⟩,
   ⟨31, 32, 4, 41, 8, 1, false⟩, ⟨32, 33, 4, 40, 8, 1, false⟩, ⟨33, 34, 4, 40, 8, 1, false⟩,
   ⟨34, 35, 4, 40, 9, 1, false⟩, ⟨35, 36, 4, 40, 9, 1, false⟩, ⟨72, 73, 8, 39, 7, 1, false⟩,
   ⟨73, 74, 8, 39, 7, 1, false⟩, ⟨74, 75, 8, 39, 7, 1, false⟩, ⟨75, 76, 8, 39, 7, 1, false⟩,
   ⟨76, 77, 8, 39, 7, 1, false⟩, ⟨77, 78, 8, 39, 7, 1, false⟩, ⟨78, 79, 8, 39, 7, 1, false⟩,
   ⟨79, 80, 8, 39, 7, 1, false⟩, ⟨80, 81, 8, 38, 7, 1, false⟩, ⟨81, 82, 8, 38, 8, 1, false⟩]
def pcp002_od1_s0_boxes_c1 : List OddFastBox :=
  [⟨82, 83, 8, 38, 8, 1, false⟩, ⟨83, 84, 8, 38, 8, 1, false⟩, ⟨84, 85, 8, 38, 8, 1, false⟩,
   ⟨85, 86, 8, 38, 9, 1, false⟩, ⟨86, 87, 8, 38, 9, 1, false⟩, ⟨174, 175, 16, 38, 8, 1, false⟩,
   ⟨175, 176, 16, 38, 8, 1, false⟩, ⟨176, 177, 16, 37, 8, 1, false⟩,
   ⟨177, 178, 16, 37, 8, 1, false⟩, ⟨178, 179, 16, 37, 8, 1, false⟩,
   ⟨179, 180, 16, 37, 8, 1, false⟩, ⟨180, 181, 16, 37, 8, 1, false⟩,
   ⟨181, 182, 16, 37, 8, 1, false⟩, ⟨182, 183, 16, 37, 8, 1, false⟩,
   ⟨183, 184, 16, 37, 8, 1, false⟩, ⟨184, 185, 16, 37, 8, 1, false⟩,
   ⟨185, 186, 16, 37, 8, 1, false⟩, ⟨186, 187, 16, 37, 8, 1, false⟩,
   ⟨187, 188, 16, 37, 8, 1, false⟩, ⟨188, 189, 16, 37, 8, 1, false⟩,
   ⟨189, 190, 16, 37, 8, 1, false⟩, ⟨190, 191, 16, 37, 7, 1, false⟩,
   ⟨191, 193, 16, 37, 10, 1, false⟩, ⟨193, 195, 16, 36, 9, 1, false⟩,
   ⟨195, 197, 16, 36, 8, 1, false⟩, ⟨197, 199, 16, 36, 8, 1, false⟩,
   ⟨199, 201, 16, 36, 7, 1, false⟩, ⟨201, 203, 16, 36, 7, 1, false⟩,
   ⟨203, 205, 16, 36, 7, 1, false⟩, ⟨205, 207, 16, 36, 7, 1, false⟩,
   ⟨207, 209, 16, 36, 7, 1, false⟩, ⟨209, 211, 16, 35, 6, 1, false⟩,
   ⟨211, 213, 16, 35, 6, 1, false⟩, ⟨213, 217, 16, 35, 8, 1, false⟩,
   ⟨217, 221, 16, 35, 7, 1, false⟩, ⟨221, 225, 16, 35, 7, 1, false⟩,
   ⟨225, 229, 16, 34, 7, 1, false⟩, ⟨229, 233, 16, 34, 6, 1, false⟩,
   ⟨233, 237, 16, 34, 6, 1, false⟩, ⟨237, 241, 16, 34, 6, 1, false⟩,
   ⟨241, 245, 16, 33, 5, 1, false⟩, ⟨245, 249, 16, 33, 5, 1, false⟩,
   ⟨249, 253, 16, 33, 5, 1, false⟩, ⟨253, 257, 16, 33, 5, 1, false⟩,
   ⟨257, 261, 16, 32, 5, 1, false⟩, ⟨261, 269, 16, 32, 7, 1, false⟩,
   ⟨269, 277, 16, 32, 7, 1, false⟩, ⟨277, 285, 16, 31, 6, 1, false⟩,
   ⟨285, 293, 16, 31, 6, 1, false⟩, ⟨293, 301, 16, 30, 5, 1, false⟩,
   ⟨301, 309, 16, 30, 5, 1, false⟩, ⟨309, 317, 16, 29, 5, 1, false⟩,
   ⟨317, 325, 16, 29, 6, 0, false⟩, ⟨325, 333, 16, 28, 6, 0, false⟩,
   ⟨333, 341, 16, 28, 5, 0, false⟩, ⟨341, 349, 16, 27, 5, 0, false⟩,
   ⟨349, 357, 16, 27, 5, 0, false⟩, ⟨357, 365, 16, 26, 5, 0, false⟩,
   ⟨365, 381, 16, 26, 7, 1, false⟩, ⟨381, 397, 16, 25, 6, 1, false⟩]
def pcp002_od1_s0_boxes_c2 : List OddFastBox :=
  [⟨397, 413, 16, 24, 6, 0, false⟩, ⟨413, 429, 16, 23, 6, 0, false⟩,
   ⟨429, 445, 16, 22, 5, 0, false⟩, ⟨445, 461, 16, 21, 5, 0, false⟩,
   ⟨461, 477, 16, 20, 5, 0, false⟩, ⟨477, 493, 16, 19, 5, 0, false⟩,
   ⟨493, 509, 16, 18, 5, 0, false⟩, ⟨509, 525, 16, 17, 5, 0, false⟩,
   ⟨525, 541, 16, 16, 5, 0, false⟩, ⟨541, 557, 16, 15, 4, 0, false⟩,
   ⟨557, 573, 16, 14, 4, 0, false⟩, ⟨573, 605, 16, 13, 7, 1, false⟩,
   ⟨605, 637, 16, 11, 6, 0, false⟩, ⟨637, 669, 16, 9, 6, 0, false⟩,
   ⟨669, 701, 16, 7, 5, 0, false⟩, ⟨701, 733, 16, 5, 5, 0, false⟩, ⟨733, 768, 16, 3, 3, 0, false⟩]
def pcp002_od1_s0_boxes : List OddFastBox :=
  pcp002_od1_s0_boxes_c0 ++ pcp002_od1_s0_boxes_c1 ++ pcp002_od1_s0_boxes_c2
private theorem pcp002_od1_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 1 48 1 768 16
      82 8 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 1 48 1 768 16
      32 16 (pcp002_od1_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_59 <|
  hr
private theorem pcp002_od1_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 1 48 1 768 16
      397 16 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 1 48 1 768 16
      82 8 (pcp002_od1_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_119 <|
  hr
private theorem pcp002_od1_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 1 48 1 768 16
      397 16 pcp002_od1_s0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od1_s0_136 <|
  checkOddSegFast_nil (by decide)
theorem pcp002_od1_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 1 48 1 768 16
      32 16 pcp002_od1_s0_boxes = true :=
  pcp002_od1_s0_ok_s0 <|
  pcp002_od1_s0_ok_s1 <|
  pcp002_od1_s0_ok_last

theorem pcp002_od1_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 1
        32 16 768 16) :=
  pcp002_oddSeg 1 32 16 (by decide) 768 16 (by decide)
    pcp002_od1_s0_boxes rfl pcp002_od1_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
