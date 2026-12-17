/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02bCore

/-!
# Mixed Odd Chunk 6 for `[0.517563,0.517625]x[1.3997,1.3999]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6rsm_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_02b_od6_0 :
    b6rsm_02b_odBoxOk 6
      ⟨56, 57, 8, 41, 10, 4, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_1 :
    b6rsm_02b_odBoxOk 6
      ⟨57, 58, 8, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_2 :
    b6rsm_02b_odBoxOk 6
      ⟨58, 59, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_3 :
    b6rsm_02b_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_4 :
    b6rsm_02b_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_5 :
    b6rsm_02b_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_6 :
    b6rsm_02b_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_7 :
    b6rsm_02b_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_8 :
    b6rsm_02b_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_9 :
    b6rsm_02b_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_10 :
    b6rsm_02b_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_11 :
    b6rsm_02b_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_12 :
    b6rsm_02b_odBoxOk 6
      ⟨249, 250, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_13 :
    b6rsm_02b_odBoxOk 6
      ⟨500, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_14 :
    b6rsm_02b_odBoxOk 6
      ⟨501, 502, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_15 :
    b6rsm_02b_odBoxOk 6
      ⟨502, 503, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_16 :
    b6rsm_02b_odBoxOk 6
      ⟨503, 504, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_17 :
    b6rsm_02b_odBoxOk 6
      ⟨504, 505, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_18 :
    b6rsm_02b_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_19 :
    b6rsm_02b_odBoxOk 6
      ⟨506, 507, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_20 :
    b6rsm_02b_odBoxOk 6
      ⟨507, 508, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_21 :
    b6rsm_02b_odBoxOk 6
      ⟨254, 255, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_22 :
    b6rsm_02b_odBoxOk 6
      ⟨255, 256, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_23 :
    b6rsm_02b_odBoxOk 6
      ⟨256, 257, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_24 :
    b6rsm_02b_odBoxOk 6
      ⟨257, 258, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_25 :
    b6rsm_02b_odBoxOk 6
      ⟨258, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_26 :
    b6rsm_02b_odBoxOk 6
      ⟨259, 261, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_27 :
    b6rsm_02b_odBoxOk 6
      ⟨261, 263, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_28 :
    b6rsm_02b_odBoxOk 6
      ⟨263, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_29 :
    b6rsm_02b_odBoxOk 6
      ⟨265, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_30 :
    b6rsm_02b_odBoxOk 6
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_31 :
    b6rsm_02b_odBoxOk 6
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_32 :
    b6rsm_02b_odBoxOk 6
      ⟨271, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_33 :
    b6rsm_02b_odBoxOk 6
      ⟨273, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_34 :
    b6rsm_02b_odBoxOk 6
      ⟨277, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_35 :
    b6rsm_02b_odBoxOk 6
      ⟨281, 285, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_36 :
    b6rsm_02b_odBoxOk 6
      ⟨285, 289, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_37 :
    b6rsm_02b_odBoxOk 6
      ⟨289, 293, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_38 :
    b6rsm_02b_odBoxOk 6
      ⟨293, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_39 :
    b6rsm_02b_odBoxOk 6
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_40 :
    b6rsm_02b_odBoxOk 6
      ⟨301, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_41 :
    b6rsm_02b_odBoxOk 6
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_42 :
    b6rsm_02b_odBoxOk 6
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_43 :
    b6rsm_02b_odBoxOk 6
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_44 :
    b6rsm_02b_odBoxOk 6
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_45 :
    b6rsm_02b_odBoxOk 6
      ⟨321, 325, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_46 :
    b6rsm_02b_odBoxOk 6
      ⟨325, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_47 :
    b6rsm_02b_odBoxOk 6
      ⟨329, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_48 :
    b6rsm_02b_odBoxOk 6
      ⟨333, 337, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_49 :
    b6rsm_02b_odBoxOk 6
      ⟨337, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_50 :
    b6rsm_02b_odBoxOk 6
      ⟨341, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_51 :
    b6rsm_02b_odBoxOk 6
      ⟨345, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_52 :
    b6rsm_02b_odBoxOk 6
      ⟨349, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_53 :
    b6rsm_02b_odBoxOk 6
      ⟨353, 357, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_54 :
    b6rsm_02b_odBoxOk 6
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_55 :
    b6rsm_02b_odBoxOk 6
      ⟨359, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_56 :
    b6rsm_02b_odBoxOk 6
      ⟨361, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_57 :
    b6rsm_02b_odBoxOk 6
      ⟨363, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_58 :
    b6rsm_02b_odBoxOk 6
      ⟨365, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_59 :
    b6rsm_02b_odBoxOk 6
      ⟨367, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_60 :
    b6rsm_02b_odBoxOk 6
      ⟨369, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_61 :
    b6rsm_02b_odBoxOk 6
      ⟨371, 373, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_62 :
    b6rsm_02b_odBoxOk 6
      ⟨373, 375, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_63 :
    b6rsm_02b_odBoxOk 6
      ⟨375, 377, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_64 :
    b6rsm_02b_odBoxOk 6
      ⟨377, 379, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_65 :
    b6rsm_02b_odBoxOk 6
      ⟨379, 381, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_66 :
    b6rsm_02b_odBoxOk 6
      ⟨381, 383, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_67 :
    b6rsm_02b_odBoxOk 6
      ⟨383, 385, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_68 :
    b6rsm_02b_odBoxOk 6
      ⟨385, 387, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_69 :
    b6rsm_02b_odBoxOk 6
      ⟨387, 389, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_70 :
    b6rsm_02b_odBoxOk 6
      ⟨389, 391, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_71 :
    b6rsm_02b_odBoxOk 6
      ⟨391, 393, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_72 :
    b6rsm_02b_odBoxOk 6
      ⟨393, 395, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_73 :
    b6rsm_02b_odBoxOk 6
      ⟨395, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_74 :
    b6rsm_02b_odBoxOk 6
      ⟨397, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_75 :
    b6rsm_02b_odBoxOk 6
      ⟨399, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_76 :
    b6rsm_02b_odBoxOk 6
      ⟨401, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_77 :
    b6rsm_02b_odBoxOk 6
      ⟨403, 407, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_78 :
    b6rsm_02b_odBoxOk 6
      ⟨407, 411, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_79 :
    b6rsm_02b_odBoxOk 6
      ⟨411, 415, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_80 :
    b6rsm_02b_odBoxOk 6
      ⟨415, 419, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_81 :
    b6rsm_02b_odBoxOk 6
      ⟨419, 423, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_82 :
    b6rsm_02b_odBoxOk 6
      ⟨423, 427, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_83 :
    b6rsm_02b_odBoxOk 6
      ⟨427, 431, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_84 :
    b6rsm_02b_odBoxOk 6
      ⟨431, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_85 :
    b6rsm_02b_odBoxOk 6
      ⟨435, 439, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_86 :
    b6rsm_02b_odBoxOk 6
      ⟨439, 447, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_87 :
    b6rsm_02b_odBoxOk 6
      ⟨447, 455, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_88 :
    b6rsm_02b_odBoxOk 6
      ⟨455, 463, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_89 :
    b6rsm_02b_odBoxOk 6
      ⟨463, 471, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_90 :
    b6rsm_02b_odBoxOk 6
      ⟨471, 479, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_91 :
    b6rsm_02b_odBoxOk 6
      ⟨479, 487, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_92 :
    b6rsm_02b_odBoxOk 6
      ⟨487, 495, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_93 :
    b6rsm_02b_odBoxOk 6
      ⟨495, 503, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_94 :
    b6rsm_02b_odBoxOk 6
      ⟨503, 511, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_95 :
    b6rsm_02b_odBoxOk 6
      ⟨511, 519, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_96 :
    b6rsm_02b_odBoxOk 6
      ⟨519, 527, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_97 :
    b6rsm_02b_odBoxOk 6
      ⟨527, 543, 32, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_98 :
    b6rsm_02b_odBoxOk 6
      ⟨543, 559, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_99 :
    b6rsm_02b_odBoxOk 6
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_100 :
    b6rsm_02b_odBoxOk 6
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_101 :
    b6rsm_02b_odBoxOk 6
      ⟨591, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_102 :
    b6rsm_02b_odBoxOk 6
      ⟨607, 623, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_103 :
    b6rsm_02b_odBoxOk 6
      ⟨623, 639, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_104 :
    b6rsm_02b_odBoxOk 6
      ⟨639, 655, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_105 :
    b6rsm_02b_odBoxOk 6
      ⟨655, 671, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_106 :
    b6rsm_02b_odBoxOk 6
      ⟨671, 687, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_107 :
    b6rsm_02b_odBoxOk 6
      ⟨687, 703, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_108 :
    b6rsm_02b_odBoxOk 6
      ⟨703, 719, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_109 :
    b6rsm_02b_odBoxOk 6
      ⟨719, 751, 32, 26, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_110 :
    b6rsm_02b_odBoxOk 6
      ⟨751, 783, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_111 :
    b6rsm_02b_odBoxOk 6
      ⟨783, 815, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_112 :
    b6rsm_02b_odBoxOk 6
      ⟨815, 847, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_113 :
    b6rsm_02b_odBoxOk 6
      ⟨847, 879, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_114 :
    b6rsm_02b_odBoxOk 6
      ⟨879, 911, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_115 :
    b6rsm_02b_odBoxOk 6
      ⟨911, 943, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_116 :
    b6rsm_02b_odBoxOk 6
      ⟨943, 975, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_117 :
    b6rsm_02b_odBoxOk 6
      ⟨975, 1007, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_118 :
    b6rsm_02b_odBoxOk 6
      ⟨1007, 1039, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_119 :
    b6rsm_02b_odBoxOk 6
      ⟨1039, 1071, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_120 :
    b6rsm_02b_odBoxOk 6
      ⟨1071, 1103, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_121 :
    b6rsm_02b_odBoxOk 6
      ⟨1103, 1135, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_122 :
    b6rsm_02b_odBoxOk 6
      ⟨1135, 1167, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_123 :
    b6rsm_02b_odBoxOk 6
      ⟨1167, 1231, 32, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_124 :
    b6rsm_02b_odBoxOk 6
      ⟨1231, 1295, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_125 :
    b6rsm_02b_odBoxOk 6
      ⟨1295, 1359, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_126 :
    b6rsm_02b_odBoxOk 6
      ⟨1359, 1423, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_127 :
    b6rsm_02b_odBoxOk 6
      ⟨2846, 2959, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_128 :
    b6rsm_02b_odBoxOk 6
      ⟨2959, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_pPos b6rsm_02b_pNeg b6rsm_02b_pPosCol b6rsm_02b_pNegCol
      41405 41410 111976 111992 80000 6
      48 1
      369 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_pPos b6rsm_02b_pNeg b6rsm_02b_pPosCol b6rsm_02b_pNegCol
      41405 41410 111976 111992 80000 6
      48 1
      7 1 (b6rsm_02b_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_59 <|
  hr
private theorem b6rsm_02b_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_pPos b6rsm_02b_pNeg b6rsm_02b_pPosCol b6rsm_02b_pNegCol
      41405 41410 111976 111992 80000 6
      48 1
      1071 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_pPos b6rsm_02b_pNeg b6rsm_02b_pPosCol b6rsm_02b_pNegCol
      41405 41410 111976 111992 80000 6
      48 1
      369 32 (b6rsm_02b_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_119 <|
  hr
private theorem b6rsm_02b_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_pPos b6rsm_02b_pNeg b6rsm_02b_pPosCol b6rsm_02b_pNegCol
      41405 41410 111976 111992 80000 6
      48 1
      1071 32 b6rsm_02b_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_od6_128 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rsm_02b_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_pPos b6rsm_02b_pNeg b6rsm_02b_pPosCol b6rsm_02b_pNegCol
      41405 41410 111976 111992 80000 6
      48 1
      7 1 b6rsm_02b_od6_boxes = true :=
  b6rsm_02b_od6_ok_s0 <|
  b6rsm_02b_od6_ok_s1 <|
  b6rsm_02b_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
