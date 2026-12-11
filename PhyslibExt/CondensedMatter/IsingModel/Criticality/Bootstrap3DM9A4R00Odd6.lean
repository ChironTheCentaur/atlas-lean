/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A4R00Core

/-!
# Mixed Odd Chunk 6 for `[0.5165,0.517]x[1.36625,1.367813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9a4r_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9a4r_00_od6_0 :
    m9a4r_00_odBoxOk 6
      ⟨112, 113, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_1 :
    m9a4r_00_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_2 :
    m9a4r_00_odBoxOk 6
      ⟨114, 115, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_3 :
    m9a4r_00_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_4 :
    m9a4r_00_odBoxOk 6
      ⟨231, 232, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_5 :
    m9a4r_00_odBoxOk 6
      ⟨232, 233, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_6 :
    m9a4r_00_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_7 :
    m9a4r_00_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_8 :
    m9a4r_00_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_9 :
    m9a4r_00_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_10 :
    m9a4r_00_odBoxOk 6
      ⟨237, 238, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_11 :
    m9a4r_00_odBoxOk 6
      ⟨476, 477, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_12 :
    m9a4r_00_odBoxOk 6
      ⟨477, 478, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_13 :
    m9a4r_00_odBoxOk 6
      ⟨478, 479, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_14 :
    m9a4r_00_odBoxOk 6
      ⟨479, 480, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_15 :
    m9a4r_00_odBoxOk 6
      ⟨480, 481, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_16 :
    m9a4r_00_odBoxOk 6
      ⟨481, 482, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_17 :
    m9a4r_00_odBoxOk 6
      ⟨482, 483, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_18 :
    m9a4r_00_odBoxOk 6
      ⟨483, 484, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_19 :
    m9a4r_00_odBoxOk 6
      ⟨484, 485, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_20 :
    m9a4r_00_odBoxOk 6
      ⟨485, 486, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_21 :
    m9a4r_00_odBoxOk 6
      ⟨486, 487, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_22 :
    m9a4r_00_odBoxOk 6
      ⟨487, 488, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_23 :
    m9a4r_00_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_24 :
    m9a4r_00_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_25 :
    m9a4r_00_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_26 :
    m9a4r_00_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_27 :
    m9a4r_00_odBoxOk 6
      ⟨246, 247, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_28 :
    m9a4r_00_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_29 :
    m9a4r_00_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_30 :
    m9a4r_00_odBoxOk 6
      ⟨249, 250, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_31 :
    m9a4r_00_odBoxOk 6
      ⟨250, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_32 :
    m9a4r_00_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_33 :
    m9a4r_00_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_34 :
    m9a4r_00_odBoxOk 6
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_35 :
    m9a4r_00_odBoxOk 6
      ⟨254, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_36 :
    m9a4r_00_odBoxOk 6
      ⟨255, 257, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_37 :
    m9a4r_00_odBoxOk 6
      ⟨257, 259, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_38 :
    m9a4r_00_odBoxOk 6
      ⟨259, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_39 :
    m9a4r_00_odBoxOk 6
      ⟨261, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_40 :
    m9a4r_00_odBoxOk 6
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_41 :
    m9a4r_00_odBoxOk 6
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_42 :
    m9a4r_00_odBoxOk 6
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_43 :
    m9a4r_00_odBoxOk 6
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_44 :
    m9a4r_00_odBoxOk 6
      ⟨271, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_45 :
    m9a4r_00_odBoxOk 6
      ⟨273, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_46 :
    m9a4r_00_odBoxOk 6
      ⟨275, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_47 :
    m9a4r_00_odBoxOk 6
      ⟨277, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_48 :
    m9a4r_00_odBoxOk 6
      ⟨279, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_49 :
    m9a4r_00_odBoxOk 6
      ⟨281, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_50 :
    m9a4r_00_odBoxOk 6
      ⟨283, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_51 :
    m9a4r_00_odBoxOk 6
      ⟨287, 291, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_52 :
    m9a4r_00_odBoxOk 6
      ⟨291, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_53 :
    m9a4r_00_odBoxOk 6
      ⟨295, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_54 :
    m9a4r_00_odBoxOk 6
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_55 :
    m9a4r_00_odBoxOk 6
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_56 :
    m9a4r_00_odBoxOk 6
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_57 :
    m9a4r_00_odBoxOk 6
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_58 :
    m9a4r_00_odBoxOk 6
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_59 :
    m9a4r_00_odBoxOk 6
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_60 :
    m9a4r_00_odBoxOk 6
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_61 :
    m9a4r_00_odBoxOk 6
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_62 :
    m9a4r_00_odBoxOk 6
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_63 :
    m9a4r_00_odBoxOk 6
      ⟨335, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_64 :
    m9a4r_00_odBoxOk 6
      ⟨339, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_65 :
    m9a4r_00_odBoxOk 6
      ⟨343, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_66 :
    m9a4r_00_odBoxOk 6
      ⟨347, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_67 :
    m9a4r_00_odBoxOk 6
      ⟨351, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_68 :
    m9a4r_00_odBoxOk 6
      ⟨355, 359, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_69 :
    m9a4r_00_odBoxOk 6
      ⟨359, 363, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_70 :
    m9a4r_00_odBoxOk 6
      ⟨363, 367, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_71 :
    m9a4r_00_odBoxOk 6
      ⟨367, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_72 :
    m9a4r_00_odBoxOk 6
      ⟨371, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_73 :
    m9a4r_00_odBoxOk 6
      ⟨375, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_74 :
    m9a4r_00_odBoxOk 6
      ⟨379, 383, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_75 :
    m9a4r_00_odBoxOk 6
      ⟨383, 387, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_76 :
    m9a4r_00_odBoxOk 6
      ⟨387, 391, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_77 :
    m9a4r_00_odBoxOk 6
      ⟨391, 395, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_78 :
    m9a4r_00_odBoxOk 6
      ⟨395, 403, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_79 :
    m9a4r_00_odBoxOk 6
      ⟨403, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_80 :
    m9a4r_00_odBoxOk 6
      ⟨411, 419, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_81 :
    m9a4r_00_odBoxOk 6
      ⟨419, 427, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_82 :
    m9a4r_00_odBoxOk 6
      ⟨427, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_83 :
    m9a4r_00_odBoxOk 6
      ⟨435, 443, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_84 :
    m9a4r_00_odBoxOk 6
      ⟨443, 451, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_85 :
    m9a4r_00_odBoxOk 6
      ⟨451, 459, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_86 :
    m9a4r_00_odBoxOk 6
      ⟨459, 467, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_87 :
    m9a4r_00_odBoxOk 6
      ⟨467, 475, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_88 :
    m9a4r_00_odBoxOk 6
      ⟨475, 483, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_89 :
    m9a4r_00_odBoxOk 6
      ⟨483, 491, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_90 :
    m9a4r_00_odBoxOk 6
      ⟨491, 499, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_91 :
    m9a4r_00_odBoxOk 6
      ⟨499, 507, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_92 :
    m9a4r_00_odBoxOk 6
      ⟨507, 515, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_93 :
    m9a4r_00_odBoxOk 6
      ⟨515, 523, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_94 :
    m9a4r_00_odBoxOk 6
      ⟨523, 531, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_95 :
    m9a4r_00_odBoxOk 6
      ⟨531, 539, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_96 :
    m9a4r_00_odBoxOk 6
      ⟨539, 555, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_97 :
    m9a4r_00_odBoxOk 6
      ⟨555, 571, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_98 :
    m9a4r_00_odBoxOk 6
      ⟨571, 587, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_99 :
    m9a4r_00_odBoxOk 6
      ⟨587, 603, 32, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_100 :
    m9a4r_00_odBoxOk 6
      ⟨603, 619, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_101 :
    m9a4r_00_odBoxOk 6
      ⟨619, 635, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_102 :
    m9a4r_00_odBoxOk 6
      ⟨635, 651, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_103 :
    m9a4r_00_odBoxOk 6
      ⟨651, 667, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_104 :
    m9a4r_00_odBoxOk 6
      ⟨667, 683, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_105 :
    m9a4r_00_odBoxOk 6
      ⟨683, 699, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_106 :
    m9a4r_00_odBoxOk 6
      ⟨699, 715, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_107 :
    m9a4r_00_odBoxOk 6
      ⟨715, 731, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_108 :
    m9a4r_00_odBoxOk 6
      ⟨731, 747, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_109 :
    m9a4r_00_odBoxOk 6
      ⟨747, 763, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_110 :
    m9a4r_00_odBoxOk 6
      ⟨763, 795, 32, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_111 :
    m9a4r_00_odBoxOk 6
      ⟨795, 827, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_112 :
    m9a4r_00_odBoxOk 6
      ⟨827, 859, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_113 :
    m9a4r_00_odBoxOk 6
      ⟨859, 891, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_114 :
    m9a4r_00_odBoxOk 6
      ⟨891, 923, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_115 :
    m9a4r_00_odBoxOk 6
      ⟨923, 955, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_116 :
    m9a4r_00_odBoxOk 6
      ⟨955, 987, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_117 :
    m9a4r_00_odBoxOk 6
      ⟨987, 1019, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_118 :
    m9a4r_00_odBoxOk 6
      ⟨1019, 1051, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_119 :
    m9a4r_00_odBoxOk 6
      ⟨1051, 1083, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_120 :
    m9a4r_00_odBoxOk 6
      ⟨1083, 1115, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_121 :
    m9a4r_00_odBoxOk 6
      ⟨1115, 1147, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_122 :
    m9a4r_00_odBoxOk 6
      ⟨1147, 1179, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_123 :
    m9a4r_00_odBoxOk 6
      ⟨1179, 1243, 32, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_124 :
    m9a4r_00_odBoxOk 6
      ⟨1243, 1307, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_125 :
    m9a4r_00_odBoxOk 6
      ⟨1307, 1371, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_126 :
    m9a4r_00_odBoxOk 6
      ⟨1371, 1435, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_127 :
    m9a4r_00_odBoxOk 6
      ⟨2870, 2971, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_128 :
    m9a4r_00_odBoxOk 6
      ⟨2971, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 6
      48 1
      323 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 6
      48 1
      7 1 (m9a4r_00_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_59 <|
  hr
private theorem m9a4r_00_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 6
      48 1
      1083 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 6
      48 1
      323 32 (m9a4r_00_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_119 <|
  hr
private theorem m9a4r_00_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 6
      48 1
      1083 32 m9a4r_00_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od6_128 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9a4r_00_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 6
      48 1
      7 1 m9a4r_00_od6_boxes = true :=
  m9a4r_00_od6_ok_s0 <|
  m9a4r_00_od6_ok_s1 <|
  m9a4r_00_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
