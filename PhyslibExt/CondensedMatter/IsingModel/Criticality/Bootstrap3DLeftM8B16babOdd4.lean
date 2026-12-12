/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16babCore

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.517]x[1.2825,1.28375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m8b_16bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16bab_od4_0 :
    m8b_16bab_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_1 :
    m8b_16bab_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_2 :
    m8b_16bab_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_3 :
    m8b_16bab_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_4 :
    m8b_16bab_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_5 :
    m8b_16bab_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_6 :
    m8b_16bab_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_7 :
    m8b_16bab_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_8 :
    m8b_16bab_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_9 :
    m8b_16bab_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_10 :
    m8b_16bab_odBoxOk 4
      ⟨90, 91, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_11 :
    m8b_16bab_odBoxOk 4
      ⟨182, 183, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_12 :
    m8b_16bab_odBoxOk 4
      ⟨183, 184, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_13 :
    m8b_16bab_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_14 :
    m8b_16bab_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_15 :
    m8b_16bab_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_16 :
    m8b_16bab_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_17 :
    m8b_16bab_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_18 :
    m8b_16bab_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_19 :
    m8b_16bab_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_20 :
    m8b_16bab_odBoxOk 4
      ⟨382, 383, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_21 :
    m8b_16bab_odBoxOk 4
      ⟨383, 384, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_22 :
    m8b_16bab_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_23 :
    m8b_16bab_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_24 :
    m8b_16bab_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_25 :
    m8b_16bab_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_26 :
    m8b_16bab_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_27 :
    m8b_16bab_odBoxOk 4
      ⟨389, 390, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_28 :
    m8b_16bab_odBoxOk 4
      ⟨390, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_29 :
    m8b_16bab_odBoxOk 4
      ⟨391, 392, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_30 :
    m8b_16bab_odBoxOk 4
      ⟨392, 393, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_31 :
    m8b_16bab_odBoxOk 4
      ⟨393, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_32 :
    m8b_16bab_odBoxOk 4
      ⟨395, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_33 :
    m8b_16bab_odBoxOk 4
      ⟨397, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_34 :
    m8b_16bab_odBoxOk 4
      ⟨399, 401, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_35 :
    m8b_16bab_odBoxOk 4
      ⟨401, 403, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_36 :
    m8b_16bab_odBoxOk 4
      ⟨403, 405, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_37 :
    m8b_16bab_odBoxOk 4
      ⟨405, 407, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_38 :
    m8b_16bab_odBoxOk 4
      ⟨407, 409, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_39 :
    m8b_16bab_odBoxOk 4
      ⟨409, 411, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_40 :
    m8b_16bab_odBoxOk 4
      ⟨411, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_41 :
    m8b_16bab_odBoxOk 4
      ⟨413, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_42 :
    m8b_16bab_odBoxOk 4
      ⟨415, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_43 :
    m8b_16bab_odBoxOk 4
      ⟨419, 423, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_44 :
    m8b_16bab_odBoxOk 4
      ⟨423, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_45 :
    m8b_16bab_odBoxOk 4
      ⟨427, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_46 :
    m8b_16bab_odBoxOk 4
      ⟨431, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_47 :
    m8b_16bab_odBoxOk 4
      ⟨435, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_48 :
    m8b_16bab_odBoxOk 4
      ⟨439, 443, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_49 :
    m8b_16bab_odBoxOk 4
      ⟨443, 447, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_50 :
    m8b_16bab_odBoxOk 4
      ⟨447, 451, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_51 :
    m8b_16bab_odBoxOk 4
      ⟨451, 455, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_52 :
    m8b_16bab_odBoxOk 4
      ⟨455, 459, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_53 :
    m8b_16bab_odBoxOk 4
      ⟨459, 463, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_54 :
    m8b_16bab_odBoxOk 4
      ⟨463, 467, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_55 :
    m8b_16bab_odBoxOk 4
      ⟨467, 471, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_56 :
    m8b_16bab_odBoxOk 4
      ⟨471, 475, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_57 :
    m8b_16bab_odBoxOk 4
      ⟨475, 479, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_58 :
    m8b_16bab_odBoxOk 4
      ⟨479, 483, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_59 :
    m8b_16bab_odBoxOk 4
      ⟨483, 487, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_60 :
    m8b_16bab_odBoxOk 4
      ⟨487, 491, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_61 :
    m8b_16bab_odBoxOk 4
      ⟨491, 495, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_62 :
    m8b_16bab_odBoxOk 4
      ⟨495, 499, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_63 :
    m8b_16bab_odBoxOk 4
      ⟨499, 507, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_64 :
    m8b_16bab_odBoxOk 4
      ⟨507, 515, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_65 :
    m8b_16bab_odBoxOk 4
      ⟨515, 523, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_66 :
    m8b_16bab_odBoxOk 4
      ⟨523, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_67 :
    m8b_16bab_odBoxOk 4
      ⟨531, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_68 :
    m8b_16bab_odBoxOk 4
      ⟨539, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_69 :
    m8b_16bab_odBoxOk 4
      ⟨547, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_70 :
    m8b_16bab_odBoxOk 4
      ⟨555, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_71 :
    m8b_16bab_odBoxOk 4
      ⟨563, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_72 :
    m8b_16bab_odBoxOk 4
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_73 :
    m8b_16bab_odBoxOk 4
      ⟨579, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_74 :
    m8b_16bab_odBoxOk 4
      ⟨587, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_75 :
    m8b_16bab_odBoxOk 4
      ⟨595, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_76 :
    m8b_16bab_odBoxOk 4
      ⟨603, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_77 :
    m8b_16bab_odBoxOk 4
      ⟨611, 619, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_78 :
    m8b_16bab_odBoxOk 4
      ⟨619, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_79 :
    m8b_16bab_odBoxOk 4
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_80 :
    m8b_16bab_odBoxOk 4
      ⟨635, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_81 :
    m8b_16bab_odBoxOk 4
      ⟨643, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_82 :
    m8b_16bab_odBoxOk 4
      ⟨651, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_83 :
    m8b_16bab_odBoxOk 4
      ⟨659, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_84 :
    m8b_16bab_odBoxOk 4
      ⟨667, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_85 :
    m8b_16bab_odBoxOk 4
      ⟨675, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_86 :
    m8b_16bab_odBoxOk 4
      ⟨683, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_87 :
    m8b_16bab_odBoxOk 4
      ⟨691, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_88 :
    m8b_16bab_odBoxOk 4
      ⟨699, 707, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_89 :
    m8b_16bab_odBoxOk 4
      ⟨707, 715, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_90 :
    m8b_16bab_odBoxOk 4
      ⟨715, 723, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_91 :
    m8b_16bab_odBoxOk 4
      ⟨723, 731, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_92 :
    m8b_16bab_odBoxOk 4
      ⟨731, 739, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_93 :
    m8b_16bab_odBoxOk 4
      ⟨739, 747, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_94 :
    m8b_16bab_odBoxOk 4
      ⟨747, 755, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_95 :
    m8b_16bab_odBoxOk 4
      ⟨755, 763, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_96 :
    m8b_16bab_odBoxOk 4
      ⟨763, 771, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_97 :
    m8b_16bab_odBoxOk 4
      ⟨771, 779, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_98 :
    m8b_16bab_odBoxOk 4
      ⟨779, 787, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_99 :
    m8b_16bab_odBoxOk 4
      ⟨787, 795, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_100 :
    m8b_16bab_odBoxOk 4
      ⟨795, 811, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_101 :
    m8b_16bab_odBoxOk 4
      ⟨811, 827, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_102 :
    m8b_16bab_odBoxOk 4
      ⟨827, 843, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_103 :
    m8b_16bab_odBoxOk 4
      ⟨843, 859, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_104 :
    m8b_16bab_odBoxOk 4
      ⟨859, 875, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_105 :
    m8b_16bab_odBoxOk 4
      ⟨875, 891, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_106 :
    m8b_16bab_odBoxOk 4
      ⟨891, 907, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_107 :
    m8b_16bab_odBoxOk 4
      ⟨907, 923, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_108 :
    m8b_16bab_odBoxOk 4
      ⟨923, 939, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_109 :
    m8b_16bab_odBoxOk 4
      ⟨939, 955, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_110 :
    m8b_16bab_odBoxOk 4
      ⟨955, 971, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_111 :
    m8b_16bab_odBoxOk 4
      ⟨971, 987, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_112 :
    m8b_16bab_odBoxOk 4
      ⟨987, 1003, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_113 :
    m8b_16bab_odBoxOk 4
      ⟨1003, 1019, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_114 :
    m8b_16bab_odBoxOk 4
      ⟨1019, 1035, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_115 :
    m8b_16bab_odBoxOk 4
      ⟨1035, 1051, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_116 :
    m8b_16bab_odBoxOk 4
      ⟨1051, 1067, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_117 :
    m8b_16bab_odBoxOk 4
      ⟨1067, 1099, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_118 :
    m8b_16bab_odBoxOk 4
      ⟨1099, 1131, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_119 :
    m8b_16bab_odBoxOk 4
      ⟨1131, 1163, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_120 :
    m8b_16bab_odBoxOk 4
      ⟨1163, 1195, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_121 :
    m8b_16bab_odBoxOk 4
      ⟨1195, 1227, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_122 :
    m8b_16bab_odBoxOk 4
      ⟨1227, 1259, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_123 :
    m8b_16bab_odBoxOk 4
      ⟨1259, 1291, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_124 :
    m8b_16bab_odBoxOk 4
      ⟨1291, 1323, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_125 :
    m8b_16bab_odBoxOk 4
      ⟨1323, 1355, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_126 :
    m8b_16bab_odBoxOk 4
      ⟨1355, 1387, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_127 :
    m8b_16bab_odBoxOk 4
      ⟨1387, 1419, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_128 :
    m8b_16bab_odBoxOk 4
      ⟨1419, 1451, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_129 :
    m8b_16bab_odBoxOk 4
      ⟨1451, 1483, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_130 :
    m8b_16bab_odBoxOk 4
      ⟨1483, 1515, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_131 :
    m8b_16bab_odBoxOk 4
      ⟨1515, 1547, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_132 :
    m8b_16bab_odBoxOk 4
      ⟨1547, 1611, 64, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_133 :
    m8b_16bab_odBoxOk 4
      ⟨1611, 1675, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_134 :
    m8b_16bab_odBoxOk 4
      ⟨1675, 1739, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_135 :
    m8b_16bab_odBoxOk 4
      ⟨1739, 1803, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_136 :
    m8b_16bab_odBoxOk 4
      ⟨1803, 1867, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_137 :
    m8b_16bab_odBoxOk 4
      ⟨1867, 1931, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_138 :
    m8b_16bab_odBoxOk 4
      ⟨1931, 1995, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_139 :
    m8b_16bab_odBoxOk 4
      ⟨1995, 2059, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_140 :
    m8b_16bab_odBoxOk 4
      ⟨2059, 2123, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_141 :
    m8b_16bab_odBoxOk 4
      ⟨2123, 2187, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_142 :
    m8b_16bab_odBoxOk 4
      ⟨2187, 2251, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_143 :
    m8b_16bab_odBoxOk 4
      ⟨2251, 2315, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_144 :
    m8b_16bab_odBoxOk 4
      ⟨2315, 2379, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_145 :
    m8b_16bab_odBoxOk 4
      ⟨2379, 2443, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_146 :
    m8b_16bab_odBoxOk 4
      ⟨2443, 2507, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_147 :
    m8b_16bab_odBoxOk 4
      ⟨2507, 2635, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_148 :
    m8b_16bab_odBoxOk 4
      ⟨2635, 2763, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_149 :
    m8b_16bab_odBoxOk 4
      ⟨2763, 2891, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_150 :
    m8b_16bab_odBoxOk 4
      ⟨5782, 5963, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_151 :
    m8b_16bab_odBoxOk 4
      ⟨5963, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bab_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_pPos m8b_16bab_pNeg m8b_16bab_pPosCol m8b_16bab_pNegCol
      2066 2068 5130 5135 4000 4
      48 1
      487 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_pPos m8b_16bab_pNeg m8b_16bab_pPosCol m8b_16bab_pNegCol
      2066 2068 5130 5135 4000 4
      48 1
      5 1 (m8b_16bab_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_59 <|
  hr
private theorem m8b_16bab_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_pPos m8b_16bab_pNeg m8b_16bab_pPosCol m8b_16bab_pNegCol
      2066 2068 5130 5135 4000 4
      48 1
      1163 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_pPos m8b_16bab_pNeg m8b_16bab_pPosCol m8b_16bab_pNegCol
      2066 2068 5130 5135 4000 4
      48 1
      487 64 (m8b_16bab_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_119 <|
  hr
private theorem m8b_16bab_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_pPos m8b_16bab_pNeg m8b_16bab_pPosCol m8b_16bab_pNegCol
      2066 2068 5130 5135 4000 4
      48 1
      1163 64 m8b_16bab_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bab_od4_151 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_16bab_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bab_pPos m8b_16bab_pNeg m8b_16bab_pPosCol m8b_16bab_pNegCol
      2066 2068 5130 5135 4000 4
      48 1
      5 1 m8b_16bab_od4_boxes = true :=
  m8b_16bab_od4_ok_s0 <|
  m8b_16bab_od4_ok_s1 <|
  m8b_16bab_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
