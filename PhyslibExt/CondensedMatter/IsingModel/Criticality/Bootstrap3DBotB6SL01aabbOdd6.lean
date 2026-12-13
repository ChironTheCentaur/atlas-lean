/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabbCore

/-!
# Mixed Odd Chunk 6 for `[0.517744,0.517787]x[1.396875,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6sl_01aabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_01aabb_od6_0 :
    b6sl_01aabb_odBoxOk 6
      ⟨112, 113, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_1 :
    b6sl_01aabb_odBoxOk 6
      ⟨113, 114, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_2 :
    b6sl_01aabb_odBoxOk 6
      ⟨114, 115, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_3 :
    b6sl_01aabb_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_4 :
    b6sl_01aabb_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_5 :
    b6sl_01aabb_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_6 :
    b6sl_01aabb_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_7 :
    b6sl_01aabb_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_8 :
    b6sl_01aabb_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_9 :
    b6sl_01aabb_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_10 :
    b6sl_01aabb_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_11 :
    b6sl_01aabb_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_12 :
    b6sl_01aabb_odBoxOk 6
      ⟨244, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_13 :
    b6sl_01aabb_odBoxOk 6
      ⟨245, 246, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_14 :
    b6sl_01aabb_odBoxOk 6
      ⟨492, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_15 :
    b6sl_01aabb_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_16 :
    b6sl_01aabb_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_17 :
    b6sl_01aabb_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_18 :
    b6sl_01aabb_odBoxOk 6
      ⟨496, 497, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_19 :
    b6sl_01aabb_odBoxOk 6
      ⟨497, 498, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_20 :
    b6sl_01aabb_odBoxOk 6
      ⟨498, 499, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_21 :
    b6sl_01aabb_odBoxOk 6
      ⟨499, 500, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_22 :
    b6sl_01aabb_odBoxOk 6
      ⟨500, 501, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_23 :
    b6sl_01aabb_odBoxOk 6
      ⟨501, 502, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_24 :
    b6sl_01aabb_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_25 :
    b6sl_01aabb_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_26 :
    b6sl_01aabb_odBoxOk 6
      ⟨252, 253, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_27 :
    b6sl_01aabb_odBoxOk 6
      ⟨253, 254, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_28 :
    b6sl_01aabb_odBoxOk 6
      ⟨254, 255, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_29 :
    b6sl_01aabb_odBoxOk 6
      ⟨255, 256, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_30 :
    b6sl_01aabb_odBoxOk 6
      ⟨256, 257, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_31 :
    b6sl_01aabb_odBoxOk 6
      ⟨257, 258, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_32 :
    b6sl_01aabb_odBoxOk 6
      ⟨258, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_33 :
    b6sl_01aabb_odBoxOk 6
      ⟨259, 261, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_34 :
    b6sl_01aabb_odBoxOk 6
      ⟨261, 263, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_35 :
    b6sl_01aabb_odBoxOk 6
      ⟨263, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_36 :
    b6sl_01aabb_odBoxOk 6
      ⟨265, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_37 :
    b6sl_01aabb_odBoxOk 6
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_38 :
    b6sl_01aabb_odBoxOk 6
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_39 :
    b6sl_01aabb_odBoxOk 6
      ⟨271, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_40 :
    b6sl_01aabb_odBoxOk 6
      ⟨273, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_41 :
    b6sl_01aabb_odBoxOk 6
      ⟨275, 277, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_42 :
    b6sl_01aabb_odBoxOk 6
      ⟨277, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_43 :
    b6sl_01aabb_odBoxOk 6
      ⟨279, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_44 :
    b6sl_01aabb_odBoxOk 6
      ⟨281, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_45 :
    b6sl_01aabb_odBoxOk 6
      ⟨283, 287, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_46 :
    b6sl_01aabb_odBoxOk 6
      ⟨287, 291, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_47 :
    b6sl_01aabb_odBoxOk 6
      ⟨291, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_48 :
    b6sl_01aabb_odBoxOk 6
      ⟨295, 299, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_49 :
    b6sl_01aabb_odBoxOk 6
      ⟨299, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_50 :
    b6sl_01aabb_odBoxOk 6
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_51 :
    b6sl_01aabb_odBoxOk 6
      ⟨307, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_52 :
    b6sl_01aabb_odBoxOk 6
      ⟨311, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_53 :
    b6sl_01aabb_odBoxOk 6
      ⟨315, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_54 :
    b6sl_01aabb_odBoxOk 6
      ⟨319, 323, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_55 :
    b6sl_01aabb_odBoxOk 6
      ⟨323, 327, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_56 :
    b6sl_01aabb_odBoxOk 6
      ⟨327, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_57 :
    b6sl_01aabb_odBoxOk 6
      ⟨331, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_58 :
    b6sl_01aabb_odBoxOk 6
      ⟨335, 339, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_59 :
    b6sl_01aabb_odBoxOk 6
      ⟨339, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_60 :
    b6sl_01aabb_odBoxOk 6
      ⟨341, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_61 :
    b6sl_01aabb_odBoxOk 6
      ⟨343, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_62 :
    b6sl_01aabb_odBoxOk 6
      ⟨345, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_63 :
    b6sl_01aabb_odBoxOk 6
      ⟨347, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_64 :
    b6sl_01aabb_odBoxOk 6
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_65 :
    b6sl_01aabb_odBoxOk 6
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_66 :
    b6sl_01aabb_odBoxOk 6
      ⟨353, 355, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_67 :
    b6sl_01aabb_odBoxOk 6
      ⟨355, 357, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_68 :
    b6sl_01aabb_odBoxOk 6
      ⟨357, 359, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_69 :
    b6sl_01aabb_odBoxOk 6
      ⟨359, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_70 :
    b6sl_01aabb_odBoxOk 6
      ⟨361, 363, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_71 :
    b6sl_01aabb_odBoxOk 6
      ⟨363, 365, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_72 :
    b6sl_01aabb_odBoxOk 6
      ⟨365, 367, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_73 :
    b6sl_01aabb_odBoxOk 6
      ⟨367, 369, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_74 :
    b6sl_01aabb_odBoxOk 6
      ⟨369, 371, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_75 :
    b6sl_01aabb_odBoxOk 6
      ⟨371, 373, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_76 :
    b6sl_01aabb_odBoxOk 6
      ⟨373, 375, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_77 :
    b6sl_01aabb_odBoxOk 6
      ⟨375, 377, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_78 :
    b6sl_01aabb_odBoxOk 6
      ⟨377, 379, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_79 :
    b6sl_01aabb_odBoxOk 6
      ⟨379, 381, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_80 :
    b6sl_01aabb_odBoxOk 6
      ⟨381, 383, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_81 :
    b6sl_01aabb_odBoxOk 6
      ⟨383, 385, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_82 :
    b6sl_01aabb_odBoxOk 6
      ⟨385, 387, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_83 :
    b6sl_01aabb_odBoxOk 6
      ⟨387, 389, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_84 :
    b6sl_01aabb_odBoxOk 6
      ⟨389, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_85 :
    b6sl_01aabb_odBoxOk 6
      ⟨391, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_86 :
    b6sl_01aabb_odBoxOk 6
      ⟨393, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_87 :
    b6sl_01aabb_odBoxOk 6
      ⟨395, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_88 :
    b6sl_01aabb_odBoxOk 6
      ⟨397, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_89 :
    b6sl_01aabb_odBoxOk 6
      ⟨399, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_90 :
    b6sl_01aabb_odBoxOk 6
      ⟨401, 405, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_91 :
    b6sl_01aabb_odBoxOk 6
      ⟨405, 409, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_92 :
    b6sl_01aabb_odBoxOk 6
      ⟨409, 413, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_93 :
    b6sl_01aabb_odBoxOk 6
      ⟨413, 417, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_94 :
    b6sl_01aabb_odBoxOk 6
      ⟨417, 421, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_95 :
    b6sl_01aabb_odBoxOk 6
      ⟨421, 425, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_96 :
    b6sl_01aabb_odBoxOk 6
      ⟨425, 429, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_97 :
    b6sl_01aabb_odBoxOk 6
      ⟨429, 433, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_98 :
    b6sl_01aabb_odBoxOk 6
      ⟨433, 437, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_99 :
    b6sl_01aabb_odBoxOk 6
      ⟨437, 441, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_100 :
    b6sl_01aabb_odBoxOk 6
      ⟨441, 445, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_101 :
    b6sl_01aabb_odBoxOk 6
      ⟨445, 453, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_102 :
    b6sl_01aabb_odBoxOk 6
      ⟨453, 461, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_103 :
    b6sl_01aabb_odBoxOk 6
      ⟨461, 469, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_104 :
    b6sl_01aabb_odBoxOk 6
      ⟨469, 477, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_105 :
    b6sl_01aabb_odBoxOk 6
      ⟨477, 485, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_106 :
    b6sl_01aabb_odBoxOk 6
      ⟨485, 493, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_107 :
    b6sl_01aabb_odBoxOk 6
      ⟨493, 501, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_108 :
    b6sl_01aabb_odBoxOk 6
      ⟨501, 509, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_109 :
    b6sl_01aabb_odBoxOk 6
      ⟨509, 517, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_110 :
    b6sl_01aabb_odBoxOk 6
      ⟨517, 525, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_111 :
    b6sl_01aabb_odBoxOk 6
      ⟨525, 533, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_112 :
    b6sl_01aabb_odBoxOk 6
      ⟨533, 541, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_113 :
    b6sl_01aabb_odBoxOk 6
      ⟨541, 557, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_114 :
    b6sl_01aabb_odBoxOk 6
      ⟨557, 573, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_115 :
    b6sl_01aabb_odBoxOk 6
      ⟨573, 589, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_116 :
    b6sl_01aabb_odBoxOk 6
      ⟨589, 605, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_117 :
    b6sl_01aabb_odBoxOk 6
      ⟨605, 621, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_118 :
    b6sl_01aabb_odBoxOk 6
      ⟨621, 637, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_119 :
    b6sl_01aabb_odBoxOk 6
      ⟨637, 653, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_120 :
    b6sl_01aabb_odBoxOk 6
      ⟨653, 669, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_121 :
    b6sl_01aabb_odBoxOk 6
      ⟨669, 685, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_122 :
    b6sl_01aabb_odBoxOk 6
      ⟨685, 701, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_123 :
    b6sl_01aabb_odBoxOk 6
      ⟨701, 717, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_124 :
    b6sl_01aabb_odBoxOk 6
      ⟨717, 733, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_125 :
    b6sl_01aabb_odBoxOk 6
      ⟨733, 749, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_126 :
    b6sl_01aabb_odBoxOk 6
      ⟨749, 781, 32, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_127 :
    b6sl_01aabb_odBoxOk 6
      ⟨781, 813, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_128 :
    b6sl_01aabb_odBoxOk 6
      ⟨813, 845, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_129 :
    b6sl_01aabb_odBoxOk 6
      ⟨845, 877, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_130 :
    b6sl_01aabb_odBoxOk 6
      ⟨877, 909, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_131 :
    b6sl_01aabb_odBoxOk 6
      ⟨909, 941, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_132 :
    b6sl_01aabb_odBoxOk 6
      ⟨941, 973, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_133 :
    b6sl_01aabb_odBoxOk 6
      ⟨973, 1005, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_134 :
    b6sl_01aabb_odBoxOk 6
      ⟨1005, 1037, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_135 :
    b6sl_01aabb_odBoxOk 6
      ⟨1037, 1069, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_136 :
    b6sl_01aabb_odBoxOk 6
      ⟨1069, 1101, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_137 :
    b6sl_01aabb_odBoxOk 6
      ⟨1101, 1133, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_138 :
    b6sl_01aabb_odBoxOk 6
      ⟨1133, 1165, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_139 :
    b6sl_01aabb_odBoxOk 6
      ⟨1165, 1197, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_140 :
    b6sl_01aabb_odBoxOk 6
      ⟨1197, 1261, 32, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_141 :
    b6sl_01aabb_odBoxOk 6
      ⟨1261, 1325, 32, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_142 :
    b6sl_01aabb_odBoxOk 6
      ⟨1325, 1389, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_143 :
    b6sl_01aabb_odBoxOk 6
      ⟨1389, 1453, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_144 :
    b6sl_01aabb_odBoxOk 6
      ⟨2906, 2989, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_145 :
    b6sl_01aabb_odBoxOk 6
      ⟨2989, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_pPos b6sl_01aabb_pNeg b6sl_01aabb_pPosCol b6sl_01aabb_pNegCol
      82839 82846 223500 223520 160000 6
      48 1
      341 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_pPos b6sl_01aabb_pNeg b6sl_01aabb_pPosCol b6sl_01aabb_pNegCol
      82839 82846 223500 223520 160000 6
      48 1
      7 1 (b6sl_01aabb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_59 <|
  hr
private theorem b6sl_01aabb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_pPos b6sl_01aabb_pNeg b6sl_01aabb_pPosCol b6sl_01aabb_pNegCol
      82839 82846 223500 223520 160000 6
      48 1
      653 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_pPos b6sl_01aabb_pNeg b6sl_01aabb_pPosCol b6sl_01aabb_pNegCol
      82839 82846 223500 223520 160000 6
      48 1
      341 32 (b6sl_01aabb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_119 <|
  hr
private theorem b6sl_01aabb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_pPos b6sl_01aabb_pNeg b6sl_01aabb_pPosCol b6sl_01aabb_pNegCol
      82839 82846 223500 223520 160000 6
      48 1
      653 32 b6sl_01aabb_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od6_145 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sl_01aabb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_pPos b6sl_01aabb_pNeg b6sl_01aabb_pPosCol b6sl_01aabb_pNegCol
      82839 82846 223500 223520 160000 6
      48 1
      7 1 b6sl_01aabb_od6_boxes = true :=
  b6sl_01aabb_od6_ok_s0 <|
  b6sl_01aabb_od6_ok_s1 <|
  b6sl_01aabb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
