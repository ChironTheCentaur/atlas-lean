/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH06bCore

/-!
# Mixed Odd Chunk 4 for `[0.51805,0.5184]x[1.389875,1.390688]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b5bh_06b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_06b_od4_0 :
    b5bh_06b_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_1 :
    b5bh_06b_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_2 :
    b5bh_06b_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_3 :
    b5bh_06b_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_4 :
    b5bh_06b_odBoxOk 4
      ⟨42, 43, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_5 :
    b5bh_06b_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_6 :
    b5bh_06b_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_7 :
    b5bh_06b_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_8 :
    b5bh_06b_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_9 :
    b5bh_06b_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_10 :
    b5bh_06b_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_11 :
    b5bh_06b_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_12 :
    b5bh_06b_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_13 :
    b5bh_06b_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_14 :
    b5bh_06b_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_15 :
    b5bh_06b_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_16 :
    b5bh_06b_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_17 :
    b5bh_06b_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_18 :
    b5bh_06b_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_19 :
    b5bh_06b_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_20 :
    b5bh_06b_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_21 :
    b5bh_06b_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_22 :
    b5bh_06b_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_23 :
    b5bh_06b_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_24 :
    b5bh_06b_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_25 :
    b5bh_06b_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_26 :
    b5bh_06b_odBoxOk 4
      ⟨783, 784, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_27 :
    b5bh_06b_odBoxOk 4
      ⟨784, 785, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_28 :
    b5bh_06b_odBoxOk 4
      ⟨785, 786, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_29 :
    b5bh_06b_odBoxOk 4
      ⟨786, 787, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_30 :
    b5bh_06b_odBoxOk 4
      ⟨787, 788, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_31 :
    b5bh_06b_odBoxOk 4
      ⟨788, 789, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_32 :
    b5bh_06b_odBoxOk 4
      ⟨789, 790, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_33 :
    b5bh_06b_odBoxOk 4
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_34 :
    b5bh_06b_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_35 :
    b5bh_06b_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_36 :
    b5bh_06b_odBoxOk 4
      ⟨398, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_37 :
    b5bh_06b_odBoxOk 4
      ⟨399, 401, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_38 :
    b5bh_06b_odBoxOk 4
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_39 :
    b5bh_06b_odBoxOk 4
      ⟨403, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_40 :
    b5bh_06b_odBoxOk 4
      ⟨405, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_41 :
    b5bh_06b_odBoxOk 4
      ⟨407, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_42 :
    b5bh_06b_odBoxOk 4
      ⟨409, 411, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_43 :
    b5bh_06b_odBoxOk 4
      ⟨411, 415, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_44 :
    b5bh_06b_odBoxOk 4
      ⟨415, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_45 :
    b5bh_06b_odBoxOk 4
      ⟨419, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_46 :
    b5bh_06b_odBoxOk 4
      ⟨423, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_47 :
    b5bh_06b_odBoxOk 4
      ⟨427, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_48 :
    b5bh_06b_odBoxOk 4
      ⟨431, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_49 :
    b5bh_06b_odBoxOk 4
      ⟨435, 439, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_50 :
    b5bh_06b_odBoxOk 4
      ⟨439, 443, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_51 :
    b5bh_06b_odBoxOk 4
      ⟨443, 447, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_52 :
    b5bh_06b_odBoxOk 4
      ⟨447, 451, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_53 :
    b5bh_06b_odBoxOk 4
      ⟨451, 455, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_54 :
    b5bh_06b_odBoxOk 4
      ⟨455, 459, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_55 :
    b5bh_06b_odBoxOk 4
      ⟨459, 467, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_56 :
    b5bh_06b_odBoxOk 4
      ⟨467, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_57 :
    b5bh_06b_odBoxOk 4
      ⟨475, 483, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_58 :
    b5bh_06b_odBoxOk 4
      ⟨483, 491, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_59 :
    b5bh_06b_odBoxOk 4
      ⟨491, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_60 :
    b5bh_06b_odBoxOk 4
      ⟨499, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_61 :
    b5bh_06b_odBoxOk 4
      ⟨507, 515, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_62 :
    b5bh_06b_odBoxOk 4
      ⟨515, 523, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_63 :
    b5bh_06b_odBoxOk 4
      ⟨523, 531, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_64 :
    b5bh_06b_odBoxOk 4
      ⟨531, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_65 :
    b5bh_06b_odBoxOk 4
      ⟨539, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_66 :
    b5bh_06b_odBoxOk 4
      ⟨547, 555, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_67 :
    b5bh_06b_odBoxOk 4
      ⟨555, 563, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_68 :
    b5bh_06b_odBoxOk 4
      ⟨563, 571, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_69 :
    b5bh_06b_odBoxOk 4
      ⟨571, 579, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_70 :
    b5bh_06b_odBoxOk 4
      ⟨579, 587, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_71 :
    b5bh_06b_odBoxOk 4
      ⟨587, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_72 :
    b5bh_06b_odBoxOk 4
      ⟨595, 603, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_73 :
    b5bh_06b_odBoxOk 4
      ⟨603, 611, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_74 :
    b5bh_06b_odBoxOk 4
      ⟨611, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_75 :
    b5bh_06b_odBoxOk 4
      ⟨615, 619, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_76 :
    b5bh_06b_odBoxOk 4
      ⟨619, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_77 :
    b5bh_06b_odBoxOk 4
      ⟨623, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_78 :
    b5bh_06b_odBoxOk 4
      ⟨627, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_79 :
    b5bh_06b_odBoxOk 4
      ⟨631, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_80 :
    b5bh_06b_odBoxOk 4
      ⟨635, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_81 :
    b5bh_06b_odBoxOk 4
      ⟨639, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_82 :
    b5bh_06b_odBoxOk 4
      ⟨643, 647, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_83 :
    b5bh_06b_odBoxOk 4
      ⟨647, 651, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_84 :
    b5bh_06b_odBoxOk 4
      ⟨651, 655, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_85 :
    b5bh_06b_odBoxOk 4
      ⟨655, 659, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_86 :
    b5bh_06b_odBoxOk 4
      ⟨659, 663, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_87 :
    b5bh_06b_odBoxOk 4
      ⟨663, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_88 :
    b5bh_06b_odBoxOk 4
      ⟨667, 671, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_89 :
    b5bh_06b_odBoxOk 4
      ⟨671, 675, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_90 :
    b5bh_06b_odBoxOk 4
      ⟨675, 679, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_91 :
    b5bh_06b_odBoxOk 4
      ⟨679, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_92 :
    b5bh_06b_odBoxOk 4
      ⟨683, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_93 :
    b5bh_06b_odBoxOk 4
      ⟨687, 691, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_94 :
    b5bh_06b_odBoxOk 4
      ⟨691, 695, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_95 :
    b5bh_06b_odBoxOk 4
      ⟨695, 699, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_96 :
    b5bh_06b_odBoxOk 4
      ⟨699, 703, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_97 :
    b5bh_06b_odBoxOk 4
      ⟨703, 707, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_98 :
    b5bh_06b_odBoxOk 4
      ⟨707, 711, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_99 :
    b5bh_06b_odBoxOk 4
      ⟨711, 715, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_100 :
    b5bh_06b_odBoxOk 4
      ⟨715, 719, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_101 :
    b5bh_06b_odBoxOk 4
      ⟨719, 723, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_102 :
    b5bh_06b_odBoxOk 4
      ⟨723, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_103 :
    b5bh_06b_odBoxOk 4
      ⟨727, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_104 :
    b5bh_06b_odBoxOk 4
      ⟨731, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_105 :
    b5bh_06b_odBoxOk 4
      ⟨735, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_106 :
    b5bh_06b_odBoxOk 4
      ⟨739, 743, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_107 :
    b5bh_06b_odBoxOk 4
      ⟨743, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_108 :
    b5bh_06b_odBoxOk 4
      ⟨747, 751, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_109 :
    b5bh_06b_odBoxOk 4
      ⟨751, 759, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_110 :
    b5bh_06b_odBoxOk 4
      ⟨759, 767, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_111 :
    b5bh_06b_odBoxOk 4
      ⟨767, 775, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_112 :
    b5bh_06b_odBoxOk 4
      ⟨775, 783, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_113 :
    b5bh_06b_odBoxOk 4
      ⟨783, 791, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_114 :
    b5bh_06b_odBoxOk 4
      ⟨791, 799, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_115 :
    b5bh_06b_odBoxOk 4
      ⟨799, 807, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_116 :
    b5bh_06b_odBoxOk 4
      ⟨807, 815, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_117 :
    b5bh_06b_odBoxOk 4
      ⟨815, 823, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_118 :
    b5bh_06b_odBoxOk 4
      ⟨823, 831, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_119 :
    b5bh_06b_odBoxOk 4
      ⟨831, 839, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_120 :
    b5bh_06b_odBoxOk 4
      ⟨839, 847, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_121 :
    b5bh_06b_odBoxOk 4
      ⟨847, 855, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_122 :
    b5bh_06b_odBoxOk 4
      ⟨855, 871, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_123 :
    b5bh_06b_odBoxOk 4
      ⟨871, 887, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_124 :
    b5bh_06b_odBoxOk 4
      ⟨887, 903, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_125 :
    b5bh_06b_odBoxOk 4
      ⟨903, 919, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_126 :
    b5bh_06b_odBoxOk 4
      ⟨919, 935, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_127 :
    b5bh_06b_odBoxOk 4
      ⟨935, 951, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_128 :
    b5bh_06b_odBoxOk 4
      ⟨951, 967, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_129 :
    b5bh_06b_odBoxOk 4
      ⟨967, 983, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_130 :
    b5bh_06b_odBoxOk 4
      ⟨983, 999, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_131 :
    b5bh_06b_odBoxOk 4
      ⟨999, 1015, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_132 :
    b5bh_06b_odBoxOk 4
      ⟨1015, 1031, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_133 :
    b5bh_06b_odBoxOk 4
      ⟨1031, 1047, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_134 :
    b5bh_06b_odBoxOk 4
      ⟨1047, 1063, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_135 :
    b5bh_06b_odBoxOk 4
      ⟨1063, 1079, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_136 :
    b5bh_06b_odBoxOk 4
      ⟨1079, 1111, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_137 :
    b5bh_06b_odBoxOk 4
      ⟨1111, 1143, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_138 :
    b5bh_06b_odBoxOk 4
      ⟨1143, 1175, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_139 :
    b5bh_06b_odBoxOk 4
      ⟨1175, 1207, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_140 :
    b5bh_06b_odBoxOk 4
      ⟨1207, 1239, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_141 :
    b5bh_06b_odBoxOk 4
      ⟨1239, 1271, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_142 :
    b5bh_06b_odBoxOk 4
      ⟨1271, 1303, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_143 :
    b5bh_06b_odBoxOk 4
      ⟨1303, 1335, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_144 :
    b5bh_06b_odBoxOk 4
      ⟨1335, 1367, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_145 :
    b5bh_06b_odBoxOk 4
      ⟨1367, 1399, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_146 :
    b5bh_06b_odBoxOk 4
      ⟨1399, 1431, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_147 :
    b5bh_06b_odBoxOk 4
      ⟨1431, 1463, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_148 :
    b5bh_06b_odBoxOk 4
      ⟨1463, 1495, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_149 :
    b5bh_06b_odBoxOk 4
      ⟨1495, 1527, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_150 :
    b5bh_06b_odBoxOk 4
      ⟨1527, 1559, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_151 :
    b5bh_06b_odBoxOk 4
      ⟨1559, 1591, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_152 :
    b5bh_06b_odBoxOk 4
      ⟨1591, 1655, 64, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_153 :
    b5bh_06b_odBoxOk 4
      ⟨1655, 1719, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_154 :
    b5bh_06b_odBoxOk 4
      ⟨1719, 1783, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_155 :
    b5bh_06b_odBoxOk 4
      ⟨1783, 1847, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_156 :
    b5bh_06b_odBoxOk 4
      ⟨1847, 1911, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_157 :
    b5bh_06b_odBoxOk 4
      ⟨1911, 1975, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_158 :
    b5bh_06b_odBoxOk 4
      ⟨1975, 2039, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_159 :
    b5bh_06b_odBoxOk 4
      ⟨2039, 2103, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_160 :
    b5bh_06b_odBoxOk 4
      ⟨2103, 2167, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_161 :
    b5bh_06b_odBoxOk 4
      ⟨2167, 2231, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_162 :
    b5bh_06b_odBoxOk 4
      ⟨2231, 2295, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_163 :
    b5bh_06b_odBoxOk 4
      ⟨2295, 2359, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_164 :
    b5bh_06b_odBoxOk 4
      ⟨2359, 2423, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_165 :
    b5bh_06b_odBoxOk 4
      ⟨2423, 2487, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_166 :
    b5bh_06b_odBoxOk 4
      ⟨2487, 2551, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_167 :
    b5bh_06b_odBoxOk 4
      ⟨2551, 2615, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_168 :
    b5bh_06b_odBoxOk 4
      ⟨2615, 2743, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_169 :
    b5bh_06b_odBoxOk 4
      ⟨2743, 2871, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_170 :
    b5bh_06b_odBoxOk 4
      ⟨5742, 5943, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_171 :
    b5bh_06b_odBoxOk 4
      ⟨5943, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 4
      48 1
      499 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 4
      48 1
      5 1 (b5bh_06b_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_59 <|
  hr
private theorem b5bh_06b_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 4
      48 1
      839 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 4
      48 1
      499 64 (b5bh_06b_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_119 <|
  hr
private theorem b5bh_06b_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 4
      48 1
      839 64 b5bh_06b_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od4_171 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_06b_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 4
      48 1
      5 1 b5bh_06b_od4_boxes = true :=
  b5bh_06b_od4_ok_s0 <|
  b5bh_06b_od4_ok_s1 <|
  b5bh_06b_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
