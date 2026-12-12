/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0600aaabCore

/-!
# Mixed Odd Chunk 6 for `[0.515125,0.51525]x[1.394,1.39425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t06_00aaab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_00aaab_od6_0 :
    m9t06_00aaab_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_1 :
    m9t06_00aaab_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_2 :
    m9t06_00aaab_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_3 :
    m9t06_00aaab_odBoxOk 6
      ⟨58, 59, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_4 :
    m9t06_00aaab_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_5 :
    m9t06_00aaab_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_6 :
    m9t06_00aaab_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_7 :
    m9t06_00aaab_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_8 :
    m9t06_00aaab_odBoxOk 6
      ⟨122, 123, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_9 :
    m9t06_00aaab_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_10 :
    m9t06_00aaab_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_11 :
    m9t06_00aaab_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_12 :
    m9t06_00aaab_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_13 :
    m9t06_00aaab_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_14 :
    m9t06_00aaab_odBoxOk 6
      ⟨251, 252, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_15 :
    m9t06_00aaab_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_16 :
    m9t06_00aaab_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_17 :
    m9t06_00aaab_odBoxOk 6
      ⟨506, 507, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_18 :
    m9t06_00aaab_odBoxOk 6
      ⟨507, 508, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_19 :
    m9t06_00aaab_odBoxOk 6
      ⟨508, 509, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_20 :
    m9t06_00aaab_odBoxOk 6
      ⟨509, 510, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_21 :
    m9t06_00aaab_odBoxOk 6
      ⟨510, 511, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_22 :
    m9t06_00aaab_odBoxOk 6
      ⟨511, 512, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_23 :
    m9t06_00aaab_odBoxOk 6
      ⟨256, 257, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_24 :
    m9t06_00aaab_odBoxOk 6
      ⟨257, 258, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_25 :
    m9t06_00aaab_odBoxOk 6
      ⟨258, 259, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_26 :
    m9t06_00aaab_odBoxOk 6
      ⟨259, 260, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_27 :
    m9t06_00aaab_odBoxOk 6
      ⟨260, 261, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_28 :
    m9t06_00aaab_odBoxOk 6
      ⟨261, 263, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_29 :
    m9t06_00aaab_odBoxOk 6
      ⟨263, 265, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_30 :
    m9t06_00aaab_odBoxOk 6
      ⟨265, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_31 :
    m9t06_00aaab_odBoxOk 6
      ⟨267, 269, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_32 :
    m9t06_00aaab_odBoxOk 6
      ⟨269, 271, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_33 :
    m9t06_00aaab_odBoxOk 6
      ⟨271, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_34 :
    m9t06_00aaab_odBoxOk 6
      ⟨273, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_35 :
    m9t06_00aaab_odBoxOk 6
      ⟨275, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_36 :
    m9t06_00aaab_odBoxOk 6
      ⟨279, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_37 :
    m9t06_00aaab_odBoxOk 6
      ⟨283, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_38 :
    m9t06_00aaab_odBoxOk 6
      ⟨287, 291, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_39 :
    m9t06_00aaab_odBoxOk 6
      ⟨291, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_40 :
    m9t06_00aaab_odBoxOk 6
      ⟨295, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_41 :
    m9t06_00aaab_odBoxOk 6
      ⟨299, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_42 :
    m9t06_00aaab_odBoxOk 6
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_43 :
    m9t06_00aaab_odBoxOk 6
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_44 :
    m9t06_00aaab_odBoxOk 6
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_45 :
    m9t06_00aaab_odBoxOk 6
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_46 :
    m9t06_00aaab_odBoxOk 6
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_47 :
    m9t06_00aaab_odBoxOk 6
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_48 :
    m9t06_00aaab_odBoxOk 6
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_49 :
    m9t06_00aaab_odBoxOk 6
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_50 :
    m9t06_00aaab_odBoxOk 6
      ⟨335, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_51 :
    m9t06_00aaab_odBoxOk 6
      ⟨339, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_52 :
    m9t06_00aaab_odBoxOk 6
      ⟨343, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_53 :
    m9t06_00aaab_odBoxOk 6
      ⟨347, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_54 :
    m9t06_00aaab_odBoxOk 6
      ⟨351, 355, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_55 :
    m9t06_00aaab_odBoxOk 6
      ⟨355, 359, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_56 :
    m9t06_00aaab_odBoxOk 6
      ⟨359, 363, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_57 :
    m9t06_00aaab_odBoxOk 6
      ⟨363, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_58 :
    m9t06_00aaab_odBoxOk 6
      ⟨365, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_59 :
    m9t06_00aaab_odBoxOk 6
      ⟨367, 369, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_60 :
    m9t06_00aaab_odBoxOk 6
      ⟨369, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_61 :
    m9t06_00aaab_odBoxOk 6
      ⟨371, 373, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_62 :
    m9t06_00aaab_odBoxOk 6
      ⟨373, 375, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_63 :
    m9t06_00aaab_odBoxOk 6
      ⟨375, 377, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_64 :
    m9t06_00aaab_odBoxOk 6
      ⟨377, 379, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_65 :
    m9t06_00aaab_odBoxOk 6
      ⟨379, 381, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_66 :
    m9t06_00aaab_odBoxOk 6
      ⟨381, 383, 32, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_67 :
    m9t06_00aaab_odBoxOk 6
      ⟨383, 384, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_68 :
    m9t06_00aaab_odBoxOk 6
      ⟨384, 385, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_69 :
    m9t06_00aaab_odBoxOk 6
      ⟨385, 386, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_70 :
    m9t06_00aaab_odBoxOk 6
      ⟨386, 387, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_71 :
    m9t06_00aaab_odBoxOk 6
      ⟨387, 388, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_72 :
    m9t06_00aaab_odBoxOk 6
      ⟨388, 389, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_73 :
    m9t06_00aaab_odBoxOk 6
      ⟨389, 390, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_74 :
    m9t06_00aaab_odBoxOk 6
      ⟨390, 391, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_75 :
    m9t06_00aaab_odBoxOk 6
      ⟨391, 392, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_76 :
    m9t06_00aaab_odBoxOk 6
      ⟨392, 393, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_77 :
    m9t06_00aaab_odBoxOk 6
      ⟨393, 394, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_78 :
    m9t06_00aaab_odBoxOk 6
      ⟨394, 395, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_79 :
    m9t06_00aaab_odBoxOk 6
      ⟨395, 396, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_80 :
    m9t06_00aaab_odBoxOk 6
      ⟨396, 397, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_81 :
    m9t06_00aaab_odBoxOk 6
      ⟨397, 399, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_82 :
    m9t06_00aaab_odBoxOk 6
      ⟨399, 401, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_83 :
    m9t06_00aaab_odBoxOk 6
      ⟨401, 403, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_84 :
    m9t06_00aaab_odBoxOk 6
      ⟨403, 405, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_85 :
    m9t06_00aaab_odBoxOk 6
      ⟨405, 407, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_86 :
    m9t06_00aaab_odBoxOk 6
      ⟨407, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_87 :
    m9t06_00aaab_odBoxOk 6
      ⟨409, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_88 :
    m9t06_00aaab_odBoxOk 6
      ⟨411, 413, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_89 :
    m9t06_00aaab_odBoxOk 6
      ⟨413, 417, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_90 :
    m9t06_00aaab_odBoxOk 6
      ⟨417, 421, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_91 :
    m9t06_00aaab_odBoxOk 6
      ⟨421, 425, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_92 :
    m9t06_00aaab_odBoxOk 6
      ⟨425, 429, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_93 :
    m9t06_00aaab_odBoxOk 6
      ⟨429, 433, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_94 :
    m9t06_00aaab_odBoxOk 6
      ⟨433, 437, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_95 :
    m9t06_00aaab_odBoxOk 6
      ⟨437, 441, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_96 :
    m9t06_00aaab_odBoxOk 6
      ⟨441, 445, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_97 :
    m9t06_00aaab_odBoxOk 6
      ⟨445, 449, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_98 :
    m9t06_00aaab_odBoxOk 6
      ⟨449, 457, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_99 :
    m9t06_00aaab_odBoxOk 6
      ⟨457, 465, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_100 :
    m9t06_00aaab_odBoxOk 6
      ⟨465, 473, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_101 :
    m9t06_00aaab_odBoxOk 6
      ⟨473, 481, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_102 :
    m9t06_00aaab_odBoxOk 6
      ⟨481, 489, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_103 :
    m9t06_00aaab_odBoxOk 6
      ⟨489, 497, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_104 :
    m9t06_00aaab_odBoxOk 6
      ⟨497, 505, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_105 :
    m9t06_00aaab_odBoxOk 6
      ⟨505, 513, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_106 :
    m9t06_00aaab_odBoxOk 6
      ⟨513, 521, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_107 :
    m9t06_00aaab_odBoxOk 6
      ⟨521, 529, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_108 :
    m9t06_00aaab_odBoxOk 6
      ⟨529, 537, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_109 :
    m9t06_00aaab_odBoxOk 6
      ⟨537, 553, 32, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_110 :
    m9t06_00aaab_odBoxOk 6
      ⟨553, 569, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_111 :
    m9t06_00aaab_odBoxOk 6
      ⟨569, 585, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_112 :
    m9t06_00aaab_odBoxOk 6
      ⟨585, 601, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_113 :
    m9t06_00aaab_odBoxOk 6
      ⟨601, 617, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_114 :
    m9t06_00aaab_odBoxOk 6
      ⟨617, 633, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_115 :
    m9t06_00aaab_odBoxOk 6
      ⟨633, 649, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_116 :
    m9t06_00aaab_odBoxOk 6
      ⟨649, 665, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_117 :
    m9t06_00aaab_odBoxOk 6
      ⟨665, 681, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_118 :
    m9t06_00aaab_odBoxOk 6
      ⟨681, 697, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_119 :
    m9t06_00aaab_odBoxOk 6
      ⟨697, 713, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_120 :
    m9t06_00aaab_odBoxOk 6
      ⟨713, 729, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_121 :
    m9t06_00aaab_odBoxOk 6
      ⟨729, 745, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_122 :
    m9t06_00aaab_odBoxOk 6
      ⟨745, 761, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_123 :
    m9t06_00aaab_odBoxOk 6
      ⟨761, 793, 32, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_124 :
    m9t06_00aaab_odBoxOk 6
      ⟨793, 825, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_125 :
    m9t06_00aaab_odBoxOk 6
      ⟨825, 857, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_126 :
    m9t06_00aaab_odBoxOk 6
      ⟨857, 889, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_127 :
    m9t06_00aaab_odBoxOk 6
      ⟨889, 921, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_128 :
    m9t06_00aaab_odBoxOk 6
      ⟨921, 953, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_129 :
    m9t06_00aaab_odBoxOk 6
      ⟨953, 985, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_130 :
    m9t06_00aaab_odBoxOk 6
      ⟨985, 1017, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_131 :
    m9t06_00aaab_odBoxOk 6
      ⟨1017, 1049, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_132 :
    m9t06_00aaab_odBoxOk 6
      ⟨1049, 1081, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_133 :
    m9t06_00aaab_odBoxOk 6
      ⟨1081, 1113, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_134 :
    m9t06_00aaab_odBoxOk 6
      ⟨1113, 1145, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_135 :
    m9t06_00aaab_odBoxOk 6
      ⟨1145, 1177, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_136 :
    m9t06_00aaab_odBoxOk 6
      ⟨1177, 1209, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_137 :
    m9t06_00aaab_odBoxOk 6
      ⟨1209, 1241, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_138 :
    m9t06_00aaab_odBoxOk 6
      ⟨1241, 1273, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_139 :
    m9t06_00aaab_odBoxOk 6
      ⟨1273, 1337, 32, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_140 :
    m9t06_00aaab_odBoxOk 6
      ⟨1337, 1401, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_141 :
    m9t06_00aaab_odBoxOk 6
      ⟨1401, 1465, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_142 :
    m9t06_00aaab_odBoxOk 6
      ⟨1465, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00aaab_pPos m9t06_00aaab_pNeg m9t06_00aaab_pPosCol m9t06_00aaab_pNegCol
      4121 4122 11152 11154 8000 6
      48 1
      369 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00aaab_pPos m9t06_00aaab_pNeg m9t06_00aaab_pPosCol m9t06_00aaab_pNegCol
      4121 4122 11152 11154 8000 6
      48 1
      7 1 (m9t06_00aaab_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_59 <|
  hr
private theorem m9t06_00aaab_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00aaab_pPos m9t06_00aaab_pNeg m9t06_00aaab_pPosCol m9t06_00aaab_pNegCol
      4121 4122 11152 11154 8000 6
      48 1
      713 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00aaab_pPos m9t06_00aaab_pNeg m9t06_00aaab_pPosCol m9t06_00aaab_pNegCol
      4121 4122 11152 11154 8000 6
      48 1
      369 32 (m9t06_00aaab_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_119 <|
  hr
private theorem m9t06_00aaab_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00aaab_pPos m9t06_00aaab_pNeg m9t06_00aaab_pPosCol m9t06_00aaab_pNegCol
      4121 4122 11152 11154 8000 6
      48 1
      713 32 m9t06_00aaab_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od6_142 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06_00aaab_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00aaab_pPos m9t06_00aaab_pNeg m9t06_00aaab_pPosCol m9t06_00aaab_pNegCol
      4121 4122 11152 11154 8000 6
      48 1
      7 1 m9t06_00aaab_od6_boxes = true :=
  m9t06_00aaab_od6_ok_s0 <|
  m9t06_00aaab_od6_ok_s1 <|
  m9t06_00aaab_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
