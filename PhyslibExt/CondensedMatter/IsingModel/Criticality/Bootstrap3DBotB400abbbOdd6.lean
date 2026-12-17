/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400abbbCore

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.5184]x[1.32125,1.3225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b4_00abbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00abbb_od6_0 :
    b4_00abbb_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_1 :
    b4_00abbb_odBoxOk 6
      ⟨113, 114, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_2 :
    b4_00abbb_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_3 :
    b4_00abbb_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_4 :
    b4_00abbb_odBoxOk 6
      ⟨116, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_5 :
    b4_00abbb_odBoxOk 6
      ⟨234, 235, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_6 :
    b4_00abbb_odBoxOk 6
      ⟨235, 236, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_7 :
    b4_00abbb_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_8 :
    b4_00abbb_odBoxOk 6
      ⟨237, 238, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_9 :
    b4_00abbb_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_10 :
    b4_00abbb_odBoxOk 6
      ⟨239, 240, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_11 :
    b4_00abbb_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_12 :
    b4_00abbb_odBoxOk 6
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_13 :
    b4_00abbb_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_14 :
    b4_00abbb_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_15 :
    b4_00abbb_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_16 :
    b4_00abbb_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_17 :
    b4_00abbb_odBoxOk 6
      ⟨246, 247, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_18 :
    b4_00abbb_odBoxOk 6
      ⟨247, 248, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_19 :
    b4_00abbb_odBoxOk 6
      ⟨248, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_20 :
    b4_00abbb_odBoxOk 6
      ⟨249, 250, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_21 :
    b4_00abbb_odBoxOk 6
      ⟨250, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_22 :
    b4_00abbb_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_23 :
    b4_00abbb_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_24 :
    b4_00abbb_odBoxOk 6
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_25 :
    b4_00abbb_odBoxOk 6
      ⟨254, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_26 :
    b4_00abbb_odBoxOk 6
      ⟨255, 257, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_27 :
    b4_00abbb_odBoxOk 6
      ⟨257, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_28 :
    b4_00abbb_odBoxOk 6
      ⟨259, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_29 :
    b4_00abbb_odBoxOk 6
      ⟨261, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_30 :
    b4_00abbb_odBoxOk 6
      ⟨263, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_31 :
    b4_00abbb_odBoxOk 6
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_32 :
    b4_00abbb_odBoxOk 6
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_33 :
    b4_00abbb_odBoxOk 6
      ⟨269, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_34 :
    b4_00abbb_odBoxOk 6
      ⟨271, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_35 :
    b4_00abbb_odBoxOk 6
      ⟨273, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_36 :
    b4_00abbb_odBoxOk 6
      ⟨275, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_37 :
    b4_00abbb_odBoxOk 6
      ⟨277, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_38 :
    b4_00abbb_odBoxOk 6
      ⟨279, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_39 :
    b4_00abbb_odBoxOk 6
      ⟨281, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_40 :
    b4_00abbb_odBoxOk 6
      ⟨283, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_41 :
    b4_00abbb_odBoxOk 6
      ⟨285, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_42 :
    b4_00abbb_odBoxOk 6
      ⟨287, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_43 :
    b4_00abbb_odBoxOk 6
      ⟨289, 291, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_44 :
    b4_00abbb_odBoxOk 6
      ⟨291, 295, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_45 :
    b4_00abbb_odBoxOk 6
      ⟨295, 299, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_46 :
    b4_00abbb_odBoxOk 6
      ⟨299, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_47 :
    b4_00abbb_odBoxOk 6
      ⟨303, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_48 :
    b4_00abbb_odBoxOk 6
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_49 :
    b4_00abbb_odBoxOk 6
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_50 :
    b4_00abbb_odBoxOk 6
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_51 :
    b4_00abbb_odBoxOk 6
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_52 :
    b4_00abbb_odBoxOk 6
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_53 :
    b4_00abbb_odBoxOk 6
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_54 :
    b4_00abbb_odBoxOk 6
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_55 :
    b4_00abbb_odBoxOk 6
      ⟨335, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_56 :
    b4_00abbb_odBoxOk 6
      ⟨339, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_57 :
    b4_00abbb_odBoxOk 6
      ⟨343, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_58 :
    b4_00abbb_odBoxOk 6
      ⟨347, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_59 :
    b4_00abbb_odBoxOk 6
      ⟨351, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_60 :
    b4_00abbb_odBoxOk 6
      ⟨355, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_61 :
    b4_00abbb_odBoxOk 6
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_62 :
    b4_00abbb_odBoxOk 6
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_63 :
    b4_00abbb_odBoxOk 6
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_64 :
    b4_00abbb_odBoxOk 6
      ⟨371, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_65 :
    b4_00abbb_odBoxOk 6
      ⟨375, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_66 :
    b4_00abbb_odBoxOk 6
      ⟨379, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_67 :
    b4_00abbb_odBoxOk 6
      ⟨383, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_68 :
    b4_00abbb_odBoxOk 6
      ⟨387, 391, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_69 :
    b4_00abbb_odBoxOk 6
      ⟨391, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_70 :
    b4_00abbb_odBoxOk 6
      ⟨395, 399, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_71 :
    b4_00abbb_odBoxOk 6
      ⟨399, 403, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_72 :
    b4_00abbb_odBoxOk 6
      ⟨403, 407, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_73 :
    b4_00abbb_odBoxOk 6
      ⟨407, 411, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_74 :
    b4_00abbb_odBoxOk 6
      ⟨411, 415, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_75 :
    b4_00abbb_odBoxOk 6
      ⟨415, 419, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_76 :
    b4_00abbb_odBoxOk 6
      ⟨419, 423, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_77 :
    b4_00abbb_odBoxOk 6
      ⟨423, 427, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_78 :
    b4_00abbb_odBoxOk 6
      ⟨427, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_79 :
    b4_00abbb_odBoxOk 6
      ⟨431, 435, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_80 :
    b4_00abbb_odBoxOk 6
      ⟨435, 443, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_81 :
    b4_00abbb_odBoxOk 6
      ⟨443, 451, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_82 :
    b4_00abbb_odBoxOk 6
      ⟨451, 459, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_83 :
    b4_00abbb_odBoxOk 6
      ⟨459, 467, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_84 :
    b4_00abbb_odBoxOk 6
      ⟨467, 475, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_85 :
    b4_00abbb_odBoxOk 6
      ⟨475, 483, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_86 :
    b4_00abbb_odBoxOk 6
      ⟨483, 491, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_87 :
    b4_00abbb_odBoxOk 6
      ⟨491, 499, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_88 :
    b4_00abbb_odBoxOk 6
      ⟨499, 507, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_89 :
    b4_00abbb_odBoxOk 6
      ⟨507, 515, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_90 :
    b4_00abbb_odBoxOk 6
      ⟨515, 523, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_91 :
    b4_00abbb_odBoxOk 6
      ⟨523, 531, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_92 :
    b4_00abbb_odBoxOk 6
      ⟨531, 539, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_93 :
    b4_00abbb_odBoxOk 6
      ⟨539, 547, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_94 :
    b4_00abbb_odBoxOk 6
      ⟨547, 555, 32, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_95 :
    b4_00abbb_odBoxOk 6
      ⟨555, 563, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_96 :
    b4_00abbb_odBoxOk 6
      ⟨563, 571, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_97 :
    b4_00abbb_odBoxOk 6
      ⟨571, 587, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_98 :
    b4_00abbb_odBoxOk 6
      ⟨587, 603, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_99 :
    b4_00abbb_odBoxOk 6
      ⟨603, 619, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_100 :
    b4_00abbb_odBoxOk 6
      ⟨619, 635, 32, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_101 :
    b4_00abbb_odBoxOk 6
      ⟨635, 651, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_102 :
    b4_00abbb_odBoxOk 6
      ⟨651, 667, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_103 :
    b4_00abbb_odBoxOk 6
      ⟨667, 683, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_104 :
    b4_00abbb_odBoxOk 6
      ⟨683, 699, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_105 :
    b4_00abbb_odBoxOk 6
      ⟨699, 715, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_106 :
    b4_00abbb_odBoxOk 6
      ⟨715, 731, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_107 :
    b4_00abbb_odBoxOk 6
      ⟨731, 747, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_108 :
    b4_00abbb_odBoxOk 6
      ⟨747, 763, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_109 :
    b4_00abbb_odBoxOk 6
      ⟨763, 779, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_110 :
    b4_00abbb_odBoxOk 6
      ⟨779, 795, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_111 :
    b4_00abbb_odBoxOk 6
      ⟨795, 811, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_112 :
    b4_00abbb_odBoxOk 6
      ⟨811, 843, 32, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_113 :
    b4_00abbb_odBoxOk 6
      ⟨843, 875, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_114 :
    b4_00abbb_odBoxOk 6
      ⟨875, 907, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_115 :
    b4_00abbb_odBoxOk 6
      ⟨907, 939, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_116 :
    b4_00abbb_odBoxOk 6
      ⟨939, 971, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_117 :
    b4_00abbb_odBoxOk 6
      ⟨971, 1003, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_118 :
    b4_00abbb_odBoxOk 6
      ⟨1003, 1035, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_119 :
    b4_00abbb_odBoxOk 6
      ⟨1035, 1067, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_120 :
    b4_00abbb_odBoxOk 6
      ⟨1067, 1099, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_121 :
    b4_00abbb_odBoxOk 6
      ⟨1099, 1131, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_122 :
    b4_00abbb_odBoxOk 6
      ⟨1131, 1163, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_123 :
    b4_00abbb_odBoxOk 6
      ⟨1163, 1195, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_124 :
    b4_00abbb_odBoxOk 6
      ⟨1195, 1227, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_125 :
    b4_00abbb_odBoxOk 6
      ⟨1227, 1259, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_126 :
    b4_00abbb_odBoxOk 6
      ⟨1259, 1323, 32, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_127 :
    b4_00abbb_odBoxOk 6
      ⟨1323, 1387, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_128 :
    b4_00abbb_odBoxOk 6
      ⟨1387, 1451, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_129 :
    b4_00abbb_odBoxOk 6
      ⟨2902, 2987, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_130 :
    b4_00abbb_odBoxOk 6
      ⟨2987, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00abbb_pPos b4_00abbb_pNeg b4_00abbb_pPosCol b4_00abbb_pNegCol
      10361 10368 26425 26450 20000 6
      48 1
      355 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00abbb_pPos b4_00abbb_pNeg b4_00abbb_pPosCol b4_00abbb_pNegCol
      10361 10368 26425 26450 20000 6
      48 1
      7 1 (b4_00abbb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_59 <|
  hr
private theorem b4_00abbb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00abbb_pPos b4_00abbb_pNeg b4_00abbb_pPosCol b4_00abbb_pNegCol
      10361 10368 26425 26450 20000 6
      48 1
      1067 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00abbb_pPos b4_00abbb_pNeg b4_00abbb_pPosCol b4_00abbb_pNegCol
      10361 10368 26425 26450 20000 6
      48 1
      355 32 (b4_00abbb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_119 <|
  hr
private theorem b4_00abbb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00abbb_pPos b4_00abbb_pNeg b4_00abbb_pPosCol b4_00abbb_pNegCol
      10361 10368 26425 26450 20000 6
      48 1
      1067 32 b4_00abbb_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od6_130 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_00abbb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00abbb_pPos b4_00abbb_pNeg b4_00abbb_pPosCol b4_00abbb_pNegCol
      10361 10368 26425 26450 20000 6
      48 1
      7 1 b4_00abbb_od6_boxes = true :=
  b4_00abbb_od6_ok_s0 <|
  b4_00abbb_od6_ok_s1 <|
  b4_00abbb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
