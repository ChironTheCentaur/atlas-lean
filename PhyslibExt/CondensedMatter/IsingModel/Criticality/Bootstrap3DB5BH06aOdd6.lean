/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH06aCore

/-!
# Mixed Odd Chunk 6 for `[0.5177,0.51805]x[1.389875,1.390688]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b5bh_06a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_06a_od6_0 :
    b5bh_06a_odBoxOk 6
      ⟨112, 113, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_1 :
    b5bh_06a_odBoxOk 6
      ⟨113, 114, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_2 :
    b5bh_06a_odBoxOk 6
      ⟨114, 115, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_3 :
    b5bh_06a_odBoxOk 6
      ⟨115, 116, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_4 :
    b5bh_06a_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_5 :
    b5bh_06a_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_6 :
    b5bh_06a_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_7 :
    b5bh_06a_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_8 :
    b5bh_06a_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_9 :
    b5bh_06a_odBoxOk 6
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_10 :
    b5bh_06a_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_11 :
    b5bh_06a_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_12 :
    b5bh_06a_odBoxOk 6
      ⟨244, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_13 :
    b5bh_06a_odBoxOk 6
      ⟨245, 246, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_14 :
    b5bh_06a_odBoxOk 6
      ⟨492, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_15 :
    b5bh_06a_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_16 :
    b5bh_06a_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_17 :
    b5bh_06a_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_18 :
    b5bh_06a_odBoxOk 6
      ⟨496, 497, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_19 :
    b5bh_06a_odBoxOk 6
      ⟨497, 498, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_20 :
    b5bh_06a_odBoxOk 6
      ⟨498, 499, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_21 :
    b5bh_06a_odBoxOk 6
      ⟨499, 500, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_22 :
    b5bh_06a_odBoxOk 6
      ⟨500, 501, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_23 :
    b5bh_06a_odBoxOk 6
      ⟨501, 502, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_24 :
    b5bh_06a_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_25 :
    b5bh_06a_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_26 :
    b5bh_06a_odBoxOk 6
      ⟨252, 253, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_27 :
    b5bh_06a_odBoxOk 6
      ⟨253, 254, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_28 :
    b5bh_06a_odBoxOk 6
      ⟨254, 255, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_29 :
    b5bh_06a_odBoxOk 6
      ⟨255, 256, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_30 :
    b5bh_06a_odBoxOk 6
      ⟨256, 257, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_31 :
    b5bh_06a_odBoxOk 6
      ⟨257, 258, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_32 :
    b5bh_06a_odBoxOk 6
      ⟨258, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_33 :
    b5bh_06a_odBoxOk 6
      ⟨259, 261, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_34 :
    b5bh_06a_odBoxOk 6
      ⟨261, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_35 :
    b5bh_06a_odBoxOk 6
      ⟨263, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_36 :
    b5bh_06a_odBoxOk 6
      ⟨265, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_37 :
    b5bh_06a_odBoxOk 6
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_38 :
    b5bh_06a_odBoxOk 6
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_39 :
    b5bh_06a_odBoxOk 6
      ⟨271, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_40 :
    b5bh_06a_odBoxOk 6
      ⟨273, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_41 :
    b5bh_06a_odBoxOk 6
      ⟨275, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_42 :
    b5bh_06a_odBoxOk 6
      ⟨277, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_43 :
    b5bh_06a_odBoxOk 6
      ⟨279, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_44 :
    b5bh_06a_odBoxOk 6
      ⟨281, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_45 :
    b5bh_06a_odBoxOk 6
      ⟨283, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_46 :
    b5bh_06a_odBoxOk 6
      ⟨287, 291, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_47 :
    b5bh_06a_odBoxOk 6
      ⟨291, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_48 :
    b5bh_06a_odBoxOk 6
      ⟨295, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_49 :
    b5bh_06a_odBoxOk 6
      ⟨299, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_50 :
    b5bh_06a_odBoxOk 6
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_51 :
    b5bh_06a_odBoxOk 6
      ⟨307, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_52 :
    b5bh_06a_odBoxOk 6
      ⟨311, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_53 :
    b5bh_06a_odBoxOk 6
      ⟨315, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_54 :
    b5bh_06a_odBoxOk 6
      ⟨319, 323, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_55 :
    b5bh_06a_odBoxOk 6
      ⟨323, 327, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_56 :
    b5bh_06a_odBoxOk 6
      ⟨327, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_57 :
    b5bh_06a_odBoxOk 6
      ⟨331, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_58 :
    b5bh_06a_odBoxOk 6
      ⟨335, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_59 :
    b5bh_06a_odBoxOk 6
      ⟨339, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_60 :
    b5bh_06a_odBoxOk 6
      ⟨343, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_61 :
    b5bh_06a_odBoxOk 6
      ⟨347, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_62 :
    b5bh_06a_odBoxOk 6
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_63 :
    b5bh_06a_odBoxOk 6
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_64 :
    b5bh_06a_odBoxOk 6
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_65 :
    b5bh_06a_odBoxOk 6
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_66 :
    b5bh_06a_odBoxOk 6
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_67 :
    b5bh_06a_odBoxOk 6
      ⟨359, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_68 :
    b5bh_06a_odBoxOk 6
      ⟨361, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_69 :
    b5bh_06a_odBoxOk 6
      ⟨363, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_70 :
    b5bh_06a_odBoxOk 6
      ⟨365, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_71 :
    b5bh_06a_odBoxOk 6
      ⟨367, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_72 :
    b5bh_06a_odBoxOk 6
      ⟨369, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_73 :
    b5bh_06a_odBoxOk 6
      ⟨371, 373, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_74 :
    b5bh_06a_odBoxOk 6
      ⟨373, 375, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_75 :
    b5bh_06a_odBoxOk 6
      ⟨375, 377, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_76 :
    b5bh_06a_odBoxOk 6
      ⟨377, 379, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_77 :
    b5bh_06a_odBoxOk 6
      ⟨379, 381, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_78 :
    b5bh_06a_odBoxOk 6
      ⟨381, 383, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_79 :
    b5bh_06a_odBoxOk 6
      ⟨383, 385, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_80 :
    b5bh_06a_odBoxOk 6
      ⟨385, 387, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_81 :
    b5bh_06a_odBoxOk 6
      ⟨387, 389, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_82 :
    b5bh_06a_odBoxOk 6
      ⟨389, 391, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_83 :
    b5bh_06a_odBoxOk 6
      ⟨391, 393, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_84 :
    b5bh_06a_odBoxOk 6
      ⟨393, 395, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_85 :
    b5bh_06a_odBoxOk 6
      ⟨395, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_86 :
    b5bh_06a_odBoxOk 6
      ⟨397, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_87 :
    b5bh_06a_odBoxOk 6
      ⟨399, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_88 :
    b5bh_06a_odBoxOk 6
      ⟨401, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_89 :
    b5bh_06a_odBoxOk 6
      ⟨403, 405, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_90 :
    b5bh_06a_odBoxOk 6
      ⟨405, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_91 :
    b5bh_06a_odBoxOk 6
      ⟨407, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_92 :
    b5bh_06a_odBoxOk 6
      ⟨409, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_93 :
    b5bh_06a_odBoxOk 6
      ⟨411, 413, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_94 :
    b5bh_06a_odBoxOk 6
      ⟨413, 417, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_95 :
    b5bh_06a_odBoxOk 6
      ⟨417, 421, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_96 :
    b5bh_06a_odBoxOk 6
      ⟨421, 425, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_97 :
    b5bh_06a_odBoxOk 6
      ⟨425, 429, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_98 :
    b5bh_06a_odBoxOk 6
      ⟨429, 433, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_99 :
    b5bh_06a_odBoxOk 6
      ⟨433, 437, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_100 :
    b5bh_06a_odBoxOk 6
      ⟨437, 441, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_101 :
    b5bh_06a_odBoxOk 6
      ⟨441, 445, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_102 :
    b5bh_06a_odBoxOk 6
      ⟨445, 449, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_103 :
    b5bh_06a_odBoxOk 6
      ⟨449, 453, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_104 :
    b5bh_06a_odBoxOk 6
      ⟨453, 457, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_105 :
    b5bh_06a_odBoxOk 6
      ⟨457, 461, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_106 :
    b5bh_06a_odBoxOk 6
      ⟨461, 469, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_107 :
    b5bh_06a_odBoxOk 6
      ⟨469, 477, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_108 :
    b5bh_06a_odBoxOk 6
      ⟨477, 485, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_109 :
    b5bh_06a_odBoxOk 6
      ⟨485, 493, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_110 :
    b5bh_06a_odBoxOk 6
      ⟨493, 501, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_111 :
    b5bh_06a_odBoxOk 6
      ⟨501, 509, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_112 :
    b5bh_06a_odBoxOk 6
      ⟨509, 517, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_113 :
    b5bh_06a_odBoxOk 6
      ⟨517, 525, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_114 :
    b5bh_06a_odBoxOk 6
      ⟨525, 533, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_115 :
    b5bh_06a_odBoxOk 6
      ⟨533, 541, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_116 :
    b5bh_06a_odBoxOk 6
      ⟨541, 549, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_117 :
    b5bh_06a_odBoxOk 6
      ⟨549, 557, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_118 :
    b5bh_06a_odBoxOk 6
      ⟨557, 565, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_119 :
    b5bh_06a_odBoxOk 6
      ⟨565, 581, 32, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_120 :
    b5bh_06a_odBoxOk 6
      ⟨581, 597, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_121 :
    b5bh_06a_odBoxOk 6
      ⟨597, 613, 32, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_122 :
    b5bh_06a_odBoxOk 6
      ⟨613, 629, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_123 :
    b5bh_06a_odBoxOk 6
      ⟨629, 645, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_124 :
    b5bh_06a_odBoxOk 6
      ⟨645, 661, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_125 :
    b5bh_06a_odBoxOk 6
      ⟨661, 677, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_126 :
    b5bh_06a_odBoxOk 6
      ⟨677, 693, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_127 :
    b5bh_06a_odBoxOk 6
      ⟨693, 709, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_128 :
    b5bh_06a_odBoxOk 6
      ⟨709, 725, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_129 :
    b5bh_06a_odBoxOk 6
      ⟨725, 741, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_130 :
    b5bh_06a_odBoxOk 6
      ⟨741, 757, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_131 :
    b5bh_06a_odBoxOk 6
      ⟨757, 773, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_132 :
    b5bh_06a_odBoxOk 6
      ⟨773, 789, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_133 :
    b5bh_06a_odBoxOk 6
      ⟨789, 805, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_134 :
    b5bh_06a_odBoxOk 6
      ⟨805, 837, 32, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_135 :
    b5bh_06a_odBoxOk 6
      ⟨837, 869, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_136 :
    b5bh_06a_odBoxOk 6
      ⟨869, 901, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_137 :
    b5bh_06a_odBoxOk 6
      ⟨901, 933, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_138 :
    b5bh_06a_odBoxOk 6
      ⟨933, 965, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_139 :
    b5bh_06a_odBoxOk 6
      ⟨965, 997, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_140 :
    b5bh_06a_odBoxOk 6
      ⟨997, 1029, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_141 :
    b5bh_06a_odBoxOk 6
      ⟨1029, 1061, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_142 :
    b5bh_06a_odBoxOk 6
      ⟨1061, 1093, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_143 :
    b5bh_06a_odBoxOk 6
      ⟨1093, 1125, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_144 :
    b5bh_06a_odBoxOk 6
      ⟨1125, 1157, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_145 :
    b5bh_06a_odBoxOk 6
      ⟨1157, 1189, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_146 :
    b5bh_06a_odBoxOk 6
      ⟨1189, 1221, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_147 :
    b5bh_06a_odBoxOk 6
      ⟨1221, 1253, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_148 :
    b5bh_06a_odBoxOk 6
      ⟨1253, 1285, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_149 :
    b5bh_06a_odBoxOk 6
      ⟨1285, 1317, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_150 :
    b5bh_06a_odBoxOk 6
      ⟨1317, 1381, 32, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_151 :
    b5bh_06a_odBoxOk 6
      ⟨1381, 1445, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_152 :
    b5bh_06a_odBoxOk 6
      ⟨2890, 2981, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_153 :
    b5bh_06a_odBoxOk 6
      ⟨2981, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06a_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06a_pPos b5bh_06a_pNeg b5bh_06a_pPosCol b5bh_06a_pNegCol
      41416 41444 111190 111255 80000 6
      48 1
      343 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06a_pPos b5bh_06a_pNeg b5bh_06a_pPosCol b5bh_06a_pNegCol
      41416 41444 111190 111255 80000 6
      48 1
      7 1 (b5bh_06a_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_59 <|
  hr
private theorem b5bh_06a_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06a_pPos b5bh_06a_pNeg b5bh_06a_pPosCol b5bh_06a_pNegCol
      41416 41444 111190 111255 80000 6
      48 1
      581 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06a_pPos b5bh_06a_pNeg b5bh_06a_pPosCol b5bh_06a_pNegCol
      41416 41444 111190 111255 80000 6
      48 1
      343 32 (b5bh_06a_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_119 <|
  hr
private theorem b5bh_06a_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06a_pPos b5bh_06a_pNeg b5bh_06a_pPosCol b5bh_06a_pNegCol
      41416 41444 111190 111255 80000 6
      48 1
      581 32 b5bh_06a_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06a_od6_153 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_06a_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06a_pPos b5bh_06a_pNeg b5bh_06a_pPosCol b5bh_06a_pNegCol
      41416 41444 111190 111255 80000 6
      48 1
      7 1 b5bh_06a_od6_boxes = true :=
  b5bh_06a_od6_ok_s0 <|
  b5bh_06a_od6_ok_s1 <|
  b5bh_06a_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
