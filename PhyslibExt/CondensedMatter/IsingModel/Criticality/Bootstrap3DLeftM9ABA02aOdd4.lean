/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aCore

/-!
# Mixed Odd Chunk 4 for `[0.515,0.5155]x[1.375625,1.377188]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9aba_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_02a_od4_0 :
    m9aba_02a_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_1 :
    m9aba_02a_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_2 :
    m9aba_02a_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_3 :
    m9aba_02a_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_4 :
    m9aba_02a_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_5 :
    m9aba_02a_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_6 :
    m9aba_02a_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_7 :
    m9aba_02a_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_8 :
    m9aba_02a_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_9 :
    m9aba_02a_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_10 :
    m9aba_02a_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_11 :
    m9aba_02a_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_12 :
    m9aba_02a_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_13 :
    m9aba_02a_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_14 :
    m9aba_02a_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_15 :
    m9aba_02a_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_16 :
    m9aba_02a_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_17 :
    m9aba_02a_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_18 :
    m9aba_02a_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_19 :
    m9aba_02a_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_20 :
    m9aba_02a_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_21 :
    m9aba_02a_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_22 :
    m9aba_02a_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_23 :
    m9aba_02a_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_24 :
    m9aba_02a_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_25 :
    m9aba_02a_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_26 :
    m9aba_02a_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_27 :
    m9aba_02a_odBoxOk 4
      ⟨391, 392, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_28 :
    m9aba_02a_odBoxOk 4
      ⟨392, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_29 :
    m9aba_02a_odBoxOk 4
      ⟨393, 394, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_30 :
    m9aba_02a_odBoxOk 4
      ⟨394, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_31 :
    m9aba_02a_odBoxOk 4
      ⟨395, 396, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_32 :
    m9aba_02a_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_33 :
    m9aba_02a_odBoxOk 4
      ⟨397, 399, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_34 :
    m9aba_02a_odBoxOk 4
      ⟨399, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_35 :
    m9aba_02a_odBoxOk 4
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_36 :
    m9aba_02a_odBoxOk 4
      ⟨403, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_37 :
    m9aba_02a_odBoxOk 4
      ⟨405, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_38 :
    m9aba_02a_odBoxOk 4
      ⟨407, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_39 :
    m9aba_02a_odBoxOk 4
      ⟨409, 411, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_40 :
    m9aba_02a_odBoxOk 4
      ⟨411, 415, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_41 :
    m9aba_02a_odBoxOk 4
      ⟨415, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_42 :
    m9aba_02a_odBoxOk 4
      ⟨419, 423, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_43 :
    m9aba_02a_odBoxOk 4
      ⟨423, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_44 :
    m9aba_02a_odBoxOk 4
      ⟨427, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_45 :
    m9aba_02a_odBoxOk 4
      ⟨431, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_46 :
    m9aba_02a_odBoxOk 4
      ⟨435, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_47 :
    m9aba_02a_odBoxOk 4
      ⟨439, 443, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_48 :
    m9aba_02a_odBoxOk 4
      ⟨443, 447, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_49 :
    m9aba_02a_odBoxOk 4
      ⟨447, 451, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_50 :
    m9aba_02a_odBoxOk 4
      ⟨451, 455, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_51 :
    m9aba_02a_odBoxOk 4
      ⟨455, 459, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_52 :
    m9aba_02a_odBoxOk 4
      ⟨459, 467, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_53 :
    m9aba_02a_odBoxOk 4
      ⟨467, 475, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_54 :
    m9aba_02a_odBoxOk 4
      ⟨475, 483, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_55 :
    m9aba_02a_odBoxOk 4
      ⟨483, 491, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_56 :
    m9aba_02a_odBoxOk 4
      ⟨491, 499, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_57 :
    m9aba_02a_odBoxOk 4
      ⟨499, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_58 :
    m9aba_02a_odBoxOk 4
      ⟨507, 515, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_59 :
    m9aba_02a_odBoxOk 4
      ⟨515, 523, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_60 :
    m9aba_02a_odBoxOk 4
      ⟨523, 531, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_61 :
    m9aba_02a_odBoxOk 4
      ⟨531, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_62 :
    m9aba_02a_odBoxOk 4
      ⟨539, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_63 :
    m9aba_02a_odBoxOk 4
      ⟨547, 555, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_64 :
    m9aba_02a_odBoxOk 4
      ⟨555, 563, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_65 :
    m9aba_02a_odBoxOk 4
      ⟨563, 571, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_66 :
    m9aba_02a_odBoxOk 4
      ⟨571, 579, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_67 :
    m9aba_02a_odBoxOk 4
      ⟨579, 587, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_68 :
    m9aba_02a_odBoxOk 4
      ⟨587, 595, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_69 :
    m9aba_02a_odBoxOk 4
      ⟨595, 603, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_70 :
    m9aba_02a_odBoxOk 4
      ⟨603, 611, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_71 :
    m9aba_02a_odBoxOk 4
      ⟨611, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_72 :
    m9aba_02a_odBoxOk 4
      ⟨615, 619, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_73 :
    m9aba_02a_odBoxOk 4
      ⟨619, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_74 :
    m9aba_02a_odBoxOk 4
      ⟨623, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_75 :
    m9aba_02a_odBoxOk 4
      ⟨627, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_76 :
    m9aba_02a_odBoxOk 4
      ⟨631, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_77 :
    m9aba_02a_odBoxOk 4
      ⟨635, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_78 :
    m9aba_02a_odBoxOk 4
      ⟨639, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_79 :
    m9aba_02a_odBoxOk 4
      ⟨643, 647, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_80 :
    m9aba_02a_odBoxOk 4
      ⟨647, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_81 :
    m9aba_02a_odBoxOk 4
      ⟨651, 655, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_82 :
    m9aba_02a_odBoxOk 4
      ⟨655, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_83 :
    m9aba_02a_odBoxOk 4
      ⟨659, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_84 :
    m9aba_02a_odBoxOk 4
      ⟨663, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_85 :
    m9aba_02a_odBoxOk 4
      ⟨667, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_86 :
    m9aba_02a_odBoxOk 4
      ⟨671, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_87 :
    m9aba_02a_odBoxOk 4
      ⟨675, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_88 :
    m9aba_02a_odBoxOk 4
      ⟨679, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_89 :
    m9aba_02a_odBoxOk 4
      ⟨683, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_90 :
    m9aba_02a_odBoxOk 4
      ⟨687, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_91 :
    m9aba_02a_odBoxOk 4
      ⟨691, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_92 :
    m9aba_02a_odBoxOk 4
      ⟨695, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_93 :
    m9aba_02a_odBoxOk 4
      ⟨699, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_94 :
    m9aba_02a_odBoxOk 4
      ⟨703, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_95 :
    m9aba_02a_odBoxOk 4
      ⟨707, 711, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_96 :
    m9aba_02a_odBoxOk 4
      ⟨711, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_97 :
    m9aba_02a_odBoxOk 4
      ⟨715, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_98 :
    m9aba_02a_odBoxOk 4
      ⟨719, 727, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_99 :
    m9aba_02a_odBoxOk 4
      ⟨727, 735, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_100 :
    m9aba_02a_odBoxOk 4
      ⟨735, 743, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_101 :
    m9aba_02a_odBoxOk 4
      ⟨743, 751, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_102 :
    m9aba_02a_odBoxOk 4
      ⟨751, 759, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_103 :
    m9aba_02a_odBoxOk 4
      ⟨759, 767, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_104 :
    m9aba_02a_odBoxOk 4
      ⟨767, 775, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_105 :
    m9aba_02a_odBoxOk 4
      ⟨775, 783, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_106 :
    m9aba_02a_odBoxOk 4
      ⟨783, 791, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_107 :
    m9aba_02a_odBoxOk 4
      ⟨791, 799, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_108 :
    m9aba_02a_odBoxOk 4
      ⟨799, 807, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_109 :
    m9aba_02a_odBoxOk 4
      ⟨807, 815, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_110 :
    m9aba_02a_odBoxOk 4
      ⟨815, 823, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_111 :
    m9aba_02a_odBoxOk 4
      ⟨823, 831, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_112 :
    m9aba_02a_odBoxOk 4
      ⟨831, 847, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_113 :
    m9aba_02a_odBoxOk 4
      ⟨847, 863, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_114 :
    m9aba_02a_odBoxOk 4
      ⟨863, 879, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_115 :
    m9aba_02a_odBoxOk 4
      ⟨879, 895, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_116 :
    m9aba_02a_odBoxOk 4
      ⟨895, 911, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_117 :
    m9aba_02a_odBoxOk 4
      ⟨911, 927, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_118 :
    m9aba_02a_odBoxOk 4
      ⟨927, 943, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_119 :
    m9aba_02a_odBoxOk 4
      ⟨943, 959, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_120 :
    m9aba_02a_odBoxOk 4
      ⟨959, 975, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_121 :
    m9aba_02a_odBoxOk 4
      ⟨975, 991, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_122 :
    m9aba_02a_odBoxOk 4
      ⟨991, 1007, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_123 :
    m9aba_02a_odBoxOk 4
      ⟨1007, 1023, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_124 :
    m9aba_02a_odBoxOk 4
      ⟨1023, 1039, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_125 :
    m9aba_02a_odBoxOk 4
      ⟨1039, 1055, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_126 :
    m9aba_02a_odBoxOk 4
      ⟨1055, 1071, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_127 :
    m9aba_02a_odBoxOk 4
      ⟨1071, 1103, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_128 :
    m9aba_02a_odBoxOk 4
      ⟨1103, 1135, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_129 :
    m9aba_02a_odBoxOk 4
      ⟨1135, 1167, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_130 :
    m9aba_02a_odBoxOk 4
      ⟨1167, 1199, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_131 :
    m9aba_02a_odBoxOk 4
      ⟨1199, 1231, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_132 :
    m9aba_02a_odBoxOk 4
      ⟨1231, 1263, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_133 :
    m9aba_02a_odBoxOk 4
      ⟨1263, 1295, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_134 :
    m9aba_02a_odBoxOk 4
      ⟨1295, 1327, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_135 :
    m9aba_02a_odBoxOk 4
      ⟨1327, 1359, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_136 :
    m9aba_02a_odBoxOk 4
      ⟨1359, 1391, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_137 :
    m9aba_02a_odBoxOk 4
      ⟨1391, 1423, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_138 :
    m9aba_02a_odBoxOk 4
      ⟨1423, 1455, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_139 :
    m9aba_02a_odBoxOk 4
      ⟨1455, 1487, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_140 :
    m9aba_02a_odBoxOk 4
      ⟨1487, 1519, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_141 :
    m9aba_02a_odBoxOk 4
      ⟨1519, 1551, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_142 :
    m9aba_02a_odBoxOk 4
      ⟨1551, 1583, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_143 :
    m9aba_02a_odBoxOk 4
      ⟨1583, 1647, 64, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_144 :
    m9aba_02a_odBoxOk 4
      ⟨1647, 1711, 64, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_145 :
    m9aba_02a_odBoxOk 4
      ⟨1711, 1775, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_146 :
    m9aba_02a_odBoxOk 4
      ⟨1775, 1839, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_147 :
    m9aba_02a_odBoxOk 4
      ⟨1839, 1903, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_148 :
    m9aba_02a_odBoxOk 4
      ⟨1903, 1967, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_149 :
    m9aba_02a_odBoxOk 4
      ⟨1967, 2031, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_150 :
    m9aba_02a_odBoxOk 4
      ⟨2031, 2095, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_151 :
    m9aba_02a_odBoxOk 4
      ⟨2095, 2159, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_152 :
    m9aba_02a_odBoxOk 4
      ⟨2159, 2223, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_153 :
    m9aba_02a_odBoxOk 4
      ⟨2223, 2287, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_154 :
    m9aba_02a_odBoxOk 4
      ⟨2287, 2351, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_155 :
    m9aba_02a_odBoxOk 4
      ⟨2351, 2415, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_156 :
    m9aba_02a_odBoxOk 4
      ⟨2415, 2479, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_157 :
    m9aba_02a_odBoxOk 4
      ⟨2479, 2543, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_158 :
    m9aba_02a_odBoxOk 4
      ⟨2543, 2607, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_159 :
    m9aba_02a_odBoxOk 4
      ⟨2607, 2735, 64, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_160 :
    m9aba_02a_odBoxOk 4
      ⟨2735, 2863, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_161 :
    m9aba_02a_odBoxOk 4
      ⟨5726, 5935, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_162 :
    m9aba_02a_odBoxOk 4
      ⟨5935, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02a_pPos m9aba_02a_pNeg m9aba_02a_pPosCol m9aba_02a_pNegCol
      8240 8248 22010 22035 16000 4
      48 1
      523 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02a_pPos m9aba_02a_pNeg m9aba_02a_pPosCol m9aba_02a_pNegCol
      8240 8248 22010 22035 16000 4
      48 1
      5 1 (m9aba_02a_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_59 <|
  hr
private theorem m9aba_02a_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02a_pPos m9aba_02a_pNeg m9aba_02a_pPosCol m9aba_02a_pNegCol
      8240 8248 22010 22035 16000 4
      48 1
      959 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02a_pPos m9aba_02a_pNeg m9aba_02a_pPosCol m9aba_02a_pNegCol
      8240 8248 22010 22035 16000 4
      48 1
      523 64 (m9aba_02a_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_119 <|
  hr
private theorem m9aba_02a_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02a_pPos m9aba_02a_pNeg m9aba_02a_pPosCol m9aba_02a_pNegCol
      8240 8248 22010 22035 16000 4
      48 1
      959 64 m9aba_02a_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od4_162 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aba_02a_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02a_pPos m9aba_02a_pNeg m9aba_02a_pPosCol m9aba_02a_pNegCol
      8240 8248 22010 22035 16000 4
      48 1
      5 1 m9aba_02a_od4_boxes = true :=
  m9aba_02a_od4_ok_s0 <|
  m9aba_02a_od4_ok_s1 <|
  m9aba_02a_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
