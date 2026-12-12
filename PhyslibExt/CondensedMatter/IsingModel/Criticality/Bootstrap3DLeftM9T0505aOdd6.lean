/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0505aCore

/-!
# Mixed Odd Chunk 6 for `[0.516,0.5165]x[1.3925,1.393]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t05_05a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_05a_od6_0 :
    m9t05_05a_odBoxOk 6
      ⟨56, 57, 8, 41, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_1 :
    m9t05_05a_odBoxOk 6
      ⟨57, 58, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_2 :
    m9t05_05a_odBoxOk 6
      ⟨58, 59, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_3 :
    m9t05_05a_odBoxOk 6
      ⟨59, 60, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_4 :
    m9t05_05a_odBoxOk 6
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_5 :
    m9t05_05a_odBoxOk 6
      ⟨121, 122, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_6 :
    m9t05_05a_odBoxOk 6
      ⟨122, 123, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_7 :
    m9t05_05a_odBoxOk 6
      ⟨246, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_8 :
    m9t05_05a_odBoxOk 6
      ⟨247, 248, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_9 :
    m9t05_05a_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_10 :
    m9t05_05a_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_11 :
    m9t05_05a_odBoxOk 6
      ⟨250, 251, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_12 :
    m9t05_05a_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_13 :
    m9t05_05a_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_14 :
    m9t05_05a_odBoxOk 6
      ⟨504, 505, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_15 :
    m9t05_05a_odBoxOk 6
      ⟨505, 506, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_16 :
    m9t05_05a_odBoxOk 6
      ⟨506, 507, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_17 :
    m9t05_05a_odBoxOk 6
      ⟨507, 508, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_18 :
    m9t05_05a_odBoxOk 6
      ⟨508, 509, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_19 :
    m9t05_05a_odBoxOk 6
      ⟨509, 510, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_20 :
    m9t05_05a_odBoxOk 6
      ⟨255, 256, 32, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_21 :
    m9t05_05a_odBoxOk 6
      ⟨256, 257, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_22 :
    m9t05_05a_odBoxOk 6
      ⟨257, 258, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_23 :
    m9t05_05a_odBoxOk 6
      ⟨258, 259, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_24 :
    m9t05_05a_odBoxOk 6
      ⟨259, 261, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_25 :
    m9t05_05a_odBoxOk 6
      ⟨261, 263, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_26 :
    m9t05_05a_odBoxOk 6
      ⟨263, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_27 :
    m9t05_05a_odBoxOk 6
      ⟨265, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_28 :
    m9t05_05a_odBoxOk 6
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_29 :
    m9t05_05a_odBoxOk 6
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_30 :
    m9t05_05a_odBoxOk 6
      ⟨271, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_31 :
    m9t05_05a_odBoxOk 6
      ⟨275, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_32 :
    m9t05_05a_odBoxOk 6
      ⟨279, 283, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_33 :
    m9t05_05a_odBoxOk 6
      ⟨283, 287, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_34 :
    m9t05_05a_odBoxOk 6
      ⟨287, 291, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_35 :
    m9t05_05a_odBoxOk 6
      ⟨291, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_36 :
    m9t05_05a_odBoxOk 6
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_37 :
    m9t05_05a_odBoxOk 6
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_38 :
    m9t05_05a_odBoxOk 6
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_39 :
    m9t05_05a_odBoxOk 6
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_40 :
    m9t05_05a_odBoxOk 6
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_41 :
    m9t05_05a_odBoxOk 6
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_42 :
    m9t05_05a_odBoxOk 6
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_43 :
    m9t05_05a_odBoxOk 6
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_44 :
    m9t05_05a_odBoxOk 6
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_45 :
    m9t05_05a_odBoxOk 6
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_46 :
    m9t05_05a_odBoxOk 6
      ⟨335, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_47 :
    m9t05_05a_odBoxOk 6
      ⟨339, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_48 :
    m9t05_05a_odBoxOk 6
      ⟨343, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_49 :
    m9t05_05a_odBoxOk 6
      ⟨347, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_50 :
    m9t05_05a_odBoxOk 6
      ⟨351, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_51 :
    m9t05_05a_odBoxOk 6
      ⟨355, 359, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_52 :
    m9t05_05a_odBoxOk 6
      ⟨359, 363, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_53 :
    m9t05_05a_odBoxOk 6
      ⟨363, 367, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_54 :
    m9t05_05a_odBoxOk 6
      ⟨367, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_55 :
    m9t05_05a_odBoxOk 6
      ⟨369, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_56 :
    m9t05_05a_odBoxOk 6
      ⟨371, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_57 :
    m9t05_05a_odBoxOk 6
      ⟨373, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_58 :
    m9t05_05a_odBoxOk 6
      ⟨375, 377, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_59 :
    m9t05_05a_odBoxOk 6
      ⟨377, 379, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_60 :
    m9t05_05a_odBoxOk 6
      ⟨379, 381, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_61 :
    m9t05_05a_odBoxOk 6
      ⟨381, 383, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_62 :
    m9t05_05a_odBoxOk 6
      ⟨383, 385, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_63 :
    m9t05_05a_odBoxOk 6
      ⟨385, 386, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_64 :
    m9t05_05a_odBoxOk 6
      ⟨386, 387, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_65 :
    m9t05_05a_odBoxOk 6
      ⟨387, 388, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_66 :
    m9t05_05a_odBoxOk 6
      ⟨388, 389, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_67 :
    m9t05_05a_odBoxOk 6
      ⟨389, 390, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_68 :
    m9t05_05a_odBoxOk 6
      ⟨390, 391, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_69 :
    m9t05_05a_odBoxOk 6
      ⟨391, 392, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_70 :
    m9t05_05a_odBoxOk 6
      ⟨392, 393, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_71 :
    m9t05_05a_odBoxOk 6
      ⟨393, 394, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_72 :
    m9t05_05a_odBoxOk 6
      ⟨394, 395, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_73 :
    m9t05_05a_odBoxOk 6
      ⟨395, 396, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_74 :
    m9t05_05a_odBoxOk 6
      ⟨396, 397, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_75 :
    m9t05_05a_odBoxOk 6
      ⟨397, 399, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_76 :
    m9t05_05a_odBoxOk 6
      ⟨399, 401, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_77 :
    m9t05_05a_odBoxOk 6
      ⟨401, 403, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_78 :
    m9t05_05a_odBoxOk 6
      ⟨403, 405, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_79 :
    m9t05_05a_odBoxOk 6
      ⟨405, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_80 :
    m9t05_05a_odBoxOk 6
      ⟨407, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_81 :
    m9t05_05a_odBoxOk 6
      ⟨409, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_82 :
    m9t05_05a_odBoxOk 6
      ⟨411, 415, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_83 :
    m9t05_05a_odBoxOk 6
      ⟨415, 419, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_84 :
    m9t05_05a_odBoxOk 6
      ⟨419, 423, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_85 :
    m9t05_05a_odBoxOk 6
      ⟨423, 427, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_86 :
    m9t05_05a_odBoxOk 6
      ⟨427, 431, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_87 :
    m9t05_05a_odBoxOk 6
      ⟨431, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_88 :
    m9t05_05a_odBoxOk 6
      ⟨435, 439, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_89 :
    m9t05_05a_odBoxOk 6
      ⟨439, 443, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_90 :
    m9t05_05a_odBoxOk 6
      ⟨443, 451, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_91 :
    m9t05_05a_odBoxOk 6
      ⟨451, 459, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_92 :
    m9t05_05a_odBoxOk 6
      ⟨459, 467, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_93 :
    m9t05_05a_odBoxOk 6
      ⟨467, 475, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_94 :
    m9t05_05a_odBoxOk 6
      ⟨475, 483, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_95 :
    m9t05_05a_odBoxOk 6
      ⟨483, 491, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_96 :
    m9t05_05a_odBoxOk 6
      ⟨491, 499, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_97 :
    m9t05_05a_odBoxOk 6
      ⟨499, 507, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_98 :
    m9t05_05a_odBoxOk 6
      ⟨507, 515, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_99 :
    m9t05_05a_odBoxOk 6
      ⟨515, 523, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_100 :
    m9t05_05a_odBoxOk 6
      ⟨523, 539, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_101 :
    m9t05_05a_odBoxOk 6
      ⟨539, 555, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_102 :
    m9t05_05a_odBoxOk 6
      ⟨555, 571, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_103 :
    m9t05_05a_odBoxOk 6
      ⟨571, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_104 :
    m9t05_05a_odBoxOk 6
      ⟨587, 603, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_105 :
    m9t05_05a_odBoxOk 6
      ⟨603, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_106 :
    m9t05_05a_odBoxOk 6
      ⟨619, 635, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_107 :
    m9t05_05a_odBoxOk 6
      ⟨635, 651, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_108 :
    m9t05_05a_odBoxOk 6
      ⟨651, 667, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_109 :
    m9t05_05a_odBoxOk 6
      ⟨667, 683, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_110 :
    m9t05_05a_odBoxOk 6
      ⟨683, 699, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_111 :
    m9t05_05a_odBoxOk 6
      ⟨699, 731, 32, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_112 :
    m9t05_05a_odBoxOk 6
      ⟨731, 763, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_113 :
    m9t05_05a_odBoxOk 6
      ⟨763, 795, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_114 :
    m9t05_05a_odBoxOk 6
      ⟨795, 827, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_115 :
    m9t05_05a_odBoxOk 6
      ⟨827, 859, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_116 :
    m9t05_05a_odBoxOk 6
      ⟨859, 891, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_117 :
    m9t05_05a_odBoxOk 6
      ⟨891, 923, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_118 :
    m9t05_05a_odBoxOk 6
      ⟨923, 955, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_119 :
    m9t05_05a_odBoxOk 6
      ⟨955, 987, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_120 :
    m9t05_05a_odBoxOk 6
      ⟨987, 1019, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_121 :
    m9t05_05a_odBoxOk 6
      ⟨1019, 1051, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_122 :
    m9t05_05a_odBoxOk 6
      ⟨1051, 1083, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_123 :
    m9t05_05a_odBoxOk 6
      ⟨1083, 1115, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_124 :
    m9t05_05a_odBoxOk 6
      ⟨1115, 1147, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_125 :
    m9t05_05a_odBoxOk 6
      ⟨1147, 1211, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_126 :
    m9t05_05a_odBoxOk 6
      ⟨1211, 1275, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_127 :
    m9t05_05a_odBoxOk 6
      ⟨1275, 1339, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_128 :
    m9t05_05a_odBoxOk 6
      ⟨1339, 1403, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_129 :
    m9t05_05a_odBoxOk 6
      ⟨1403, 1467, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_130 :
    m9t05_05a_odBoxOk 6
      ⟨1467, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_05a_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05a_pPos m9t05_05a_pNeg m9t05_05a_pPosCol m9t05_05a_pNegCol
      1032 1033 2785 2786 2000 6
      48 1
      379 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05a_pPos m9t05_05a_pNeg m9t05_05a_pPosCol m9t05_05a_pNegCol
      1032 1033 2785 2786 2000 6
      48 1
      7 1 (m9t05_05a_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_59 <|
  hr
private theorem m9t05_05a_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05a_pPos m9t05_05a_pNeg m9t05_05a_pPosCol m9t05_05a_pNegCol
      1032 1033 2785 2786 2000 6
      48 1
      987 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05a_pPos m9t05_05a_pNeg m9t05_05a_pPosCol m9t05_05a_pNegCol
      1032 1033 2785 2786 2000 6
      48 1
      379 32 (m9t05_05a_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_119 <|
  hr
private theorem m9t05_05a_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05a_pPos m9t05_05a_pNeg m9t05_05a_pPosCol m9t05_05a_pNegCol
      1032 1033 2785 2786 2000 6
      48 1
      987 32 m9t05_05a_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_05a_od6_130 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t05_05a_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_05a_pPos m9t05_05a_pNeg m9t05_05a_pPosCol m9t05_05a_pNegCol
      1032 1033 2785 2786 2000 6
      48 1
      7 1 m9t05_05a_od6_boxes = true :=
  m9t05_05a_od6_ok_s0 <|
  m9t05_05a_od6_ok_s1 <|
  m9t05_05a_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
