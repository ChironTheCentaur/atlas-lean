/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P100Core

/-!
# Mixed Odd Chunk 4 for `[0.517,0.5177]x[1.3935,1.394]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6p1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1_00_od4_0 :
    b6p1_00_odBoxOk 4
      ⟨320, 321, 64, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_1 :
    b6p1_00_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_2 :
    b6p1_00_odBoxOk 4
      ⟨323, 327, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_3 :
    b6p1_00_odBoxOk 4
      ⟨327, 331, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_4 :
    b6p1_00_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_5 :
    b6p1_00_odBoxOk 4
      ⟨339, 347, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_6 :
    b6p1_00_odBoxOk 4
      ⟨347, 355, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_7 :
    b6p1_00_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_8 :
    b6p1_00_odBoxOk 4
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_9 :
    b6p1_00_odBoxOk 4
      ⟨363, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_10 :
    b6p1_00_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_11 :
    b6p1_00_odBoxOk 4
      ⟨371, 375, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_12 :
    b6p1_00_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_13 :
    b6p1_00_odBoxOk 4
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_14 :
    b6p1_00_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_15 :
    b6p1_00_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_16 :
    b6p1_00_odBoxOk 4
      ⟨383, 385, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_17 :
    b6p1_00_odBoxOk 4
      ⟨385, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_18 :
    b6p1_00_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_19 :
    b6p1_00_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_20 :
    b6p1_00_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_21 :
    b6p1_00_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_22 :
    b6p1_00_odBoxOk 4
      ⟨391, 392, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_23 :
    b6p1_00_odBoxOk 4
      ⟨392, 393, 64, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_24 :
    b6p1_00_odBoxOk 4
      ⟨393, 394, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_25 :
    b6p1_00_odBoxOk 4
      ⟨394, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_26 :
    b6p1_00_odBoxOk 4
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_27 :
    b6p1_00_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_28 :
    b6p1_00_odBoxOk 4
      ⟨397, 399, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_29 :
    b6p1_00_odBoxOk 4
      ⟨399, 401, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_30 :
    b6p1_00_odBoxOk 4
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_31 :
    b6p1_00_odBoxOk 4
      ⟨403, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_32 :
    b6p1_00_odBoxOk 4
      ⟨405, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_33 :
    b6p1_00_odBoxOk 4
      ⟨407, 411, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_34 :
    b6p1_00_odBoxOk 4
      ⟨411, 415, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_35 :
    b6p1_00_odBoxOk 4
      ⟨415, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_36 :
    b6p1_00_odBoxOk 4
      ⟨419, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_37 :
    b6p1_00_odBoxOk 4
      ⟨423, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_38 :
    b6p1_00_odBoxOk 4
      ⟨427, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_39 :
    b6p1_00_odBoxOk 4
      ⟨431, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_40 :
    b6p1_00_odBoxOk 4
      ⟨435, 443, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_41 :
    b6p1_00_odBoxOk 4
      ⟨443, 451, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_42 :
    b6p1_00_odBoxOk 4
      ⟨451, 459, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_43 :
    b6p1_00_odBoxOk 4
      ⟨459, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_44 :
    b6p1_00_odBoxOk 4
      ⟨467, 475, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_45 :
    b6p1_00_odBoxOk 4
      ⟨475, 483, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_46 :
    b6p1_00_odBoxOk 4
      ⟨483, 491, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_47 :
    b6p1_00_odBoxOk 4
      ⟨491, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_48 :
    b6p1_00_odBoxOk 4
      ⟨499, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_49 :
    b6p1_00_odBoxOk 4
      ⟨507, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_50 :
    b6p1_00_odBoxOk 4
      ⟨515, 523, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_51 :
    b6p1_00_odBoxOk 4
      ⟨523, 531, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_52 :
    b6p1_00_odBoxOk 4
      ⟨531, 539, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_53 :
    b6p1_00_odBoxOk 4
      ⟨539, 547, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_54 :
    b6p1_00_odBoxOk 4
      ⟨547, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_55 :
    b6p1_00_odBoxOk 4
      ⟨555, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_56 :
    b6p1_00_odBoxOk 4
      ⟨563, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_57 :
    b6p1_00_odBoxOk 4
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_58 :
    b6p1_00_odBoxOk 4
      ⟨579, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_59 :
    b6p1_00_odBoxOk 4
      ⟨587, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_60 :
    b6p1_00_odBoxOk 4
      ⟨595, 603, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_61 :
    b6p1_00_odBoxOk 4
      ⟨603, 611, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_62 :
    b6p1_00_odBoxOk 4
      ⟨611, 619, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_63 :
    b6p1_00_odBoxOk 4
      ⟨619, 627, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_64 :
    b6p1_00_odBoxOk 4
      ⟨627, 635, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_65 :
    b6p1_00_odBoxOk 4
      ⟨635, 643, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_66 :
    b6p1_00_odBoxOk 4
      ⟨643, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_67 :
    b6p1_00_odBoxOk 4
      ⟨651, 655, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_68 :
    b6p1_00_odBoxOk 4
      ⟨655, 659, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_69 :
    b6p1_00_odBoxOk 4
      ⟨659, 663, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_70 :
    b6p1_00_odBoxOk 4
      ⟨663, 667, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_71 :
    b6p1_00_odBoxOk 4
      ⟨667, 671, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_72 :
    b6p1_00_odBoxOk 4
      ⟨671, 675, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_73 :
    b6p1_00_odBoxOk 4
      ⟨675, 679, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_74 :
    b6p1_00_odBoxOk 4
      ⟨679, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_75 :
    b6p1_00_odBoxOk 4
      ⟨683, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_76 :
    b6p1_00_odBoxOk 4
      ⟨687, 691, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_77 :
    b6p1_00_odBoxOk 4
      ⟨691, 695, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_78 :
    b6p1_00_odBoxOk 4
      ⟨695, 699, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_79 :
    b6p1_00_odBoxOk 4
      ⟨699, 703, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_80 :
    b6p1_00_odBoxOk 4
      ⟨703, 707, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_81 :
    b6p1_00_odBoxOk 4
      ⟨707, 711, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_82 :
    b6p1_00_odBoxOk 4
      ⟨711, 715, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_83 :
    b6p1_00_odBoxOk 4
      ⟨715, 719, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_84 :
    b6p1_00_odBoxOk 4
      ⟨719, 723, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_85 :
    b6p1_00_odBoxOk 4
      ⟨723, 727, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_86 :
    b6p1_00_odBoxOk 4
      ⟨727, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_87 :
    b6p1_00_odBoxOk 4
      ⟨731, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_88 :
    b6p1_00_odBoxOk 4
      ⟨735, 743, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_89 :
    b6p1_00_odBoxOk 4
      ⟨743, 751, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_90 :
    b6p1_00_odBoxOk 4
      ⟨751, 759, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_91 :
    b6p1_00_odBoxOk 4
      ⟨759, 767, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_92 :
    b6p1_00_odBoxOk 4
      ⟨767, 775, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_93 :
    b6p1_00_odBoxOk 4
      ⟨775, 783, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_94 :
    b6p1_00_odBoxOk 4
      ⟨783, 791, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_95 :
    b6p1_00_odBoxOk 4
      ⟨791, 799, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_96 :
    b6p1_00_odBoxOk 4
      ⟨799, 807, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_97 :
    b6p1_00_odBoxOk 4
      ⟨807, 823, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_98 :
    b6p1_00_odBoxOk 4
      ⟨823, 839, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_99 :
    b6p1_00_odBoxOk 4
      ⟨839, 855, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_100 :
    b6p1_00_odBoxOk 4
      ⟨855, 871, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_101 :
    b6p1_00_odBoxOk 4
      ⟨871, 887, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_102 :
    b6p1_00_odBoxOk 4
      ⟨887, 903, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_103 :
    b6p1_00_odBoxOk 4
      ⟨903, 919, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_104 :
    b6p1_00_odBoxOk 4
      ⟨919, 935, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_105 :
    b6p1_00_odBoxOk 4
      ⟨935, 951, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_106 :
    b6p1_00_odBoxOk 4
      ⟨951, 967, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_107 :
    b6p1_00_odBoxOk 4
      ⟨967, 983, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_108 :
    b6p1_00_odBoxOk 4
      ⟨983, 1015, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_109 :
    b6p1_00_odBoxOk 4
      ⟨1015, 1047, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_110 :
    b6p1_00_odBoxOk 4
      ⟨1047, 1079, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_111 :
    b6p1_00_odBoxOk 4
      ⟨1079, 1111, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_112 :
    b6p1_00_odBoxOk 4
      ⟨1111, 1143, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_113 :
    b6p1_00_odBoxOk 4
      ⟨1143, 1175, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_114 :
    b6p1_00_odBoxOk 4
      ⟨1175, 1207, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_115 :
    b6p1_00_odBoxOk 4
      ⟨1207, 1239, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_116 :
    b6p1_00_odBoxOk 4
      ⟨1239, 1271, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_117 :
    b6p1_00_odBoxOk 4
      ⟨1271, 1303, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_118 :
    b6p1_00_odBoxOk 4
      ⟨1303, 1335, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_119 :
    b6p1_00_odBoxOk 4
      ⟨1335, 1367, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_120 :
    b6p1_00_odBoxOk 4
      ⟨1367, 1399, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_121 :
    b6p1_00_odBoxOk 4
      ⟨1399, 1463, 64, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_122 :
    b6p1_00_odBoxOk 4
      ⟨1463, 1527, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_123 :
    b6p1_00_odBoxOk 4
      ⟨1527, 1591, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_124 :
    b6p1_00_odBoxOk 4
      ⟨1591, 1655, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_125 :
    b6p1_00_odBoxOk 4
      ⟨1655, 1719, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_126 :
    b6p1_00_odBoxOk 4
      ⟨1719, 1783, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_127 :
    b6p1_00_odBoxOk 4
      ⟨1783, 1847, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_128 :
    b6p1_00_odBoxOk 4
      ⟨1847, 1911, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_129 :
    b6p1_00_odBoxOk 4
      ⟨1911, 1975, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_130 :
    b6p1_00_odBoxOk 4
      ⟨1975, 2039, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_131 :
    b6p1_00_odBoxOk 4
      ⟨2039, 2103, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_132 :
    b6p1_00_odBoxOk 4
      ⟨2103, 2167, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_133 :
    b6p1_00_odBoxOk 4
      ⟨2167, 2231, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_134 :
    b6p1_00_odBoxOk 4
      ⟨2231, 2295, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_135 :
    b6p1_00_odBoxOk 4
      ⟨2295, 2423, 64, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_136 :
    b6p1_00_odBoxOk 4
      ⟨2423, 2551, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_137 :
    b6p1_00_odBoxOk 4
      ⟨2551, 2679, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_138 :
    b6p1_00_odBoxOk 4
      ⟨2679, 2807, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_139 :
    b6p1_00_odBoxOk 4
      ⟨2807, 2935, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_140 :
    b6p1_00_odBoxOk 4
      ⟨2935, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6p1_00_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_00_pPos b6p1_00_pNeg b6p1_00_pPosCol b6p1_00_pNegCol
      5170 5177 13935 13940 10000 4
      48 1
      595 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_00_pPos b6p1_00_pNeg b6p1_00_pPosCol b6p1_00_pNegCol
      5170 5177 13935 13940 10000 4
      48 1
      5 1 (b6p1_00_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_59 <|
  hr
private theorem b6p1_00_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_00_pPos b6p1_00_pNeg b6p1_00_pPosCol b6p1_00_pNegCol
      5170 5177 13935 13940 10000 4
      48 1
      1367 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_00_pPos b6p1_00_pNeg b6p1_00_pPosCol b6p1_00_pNegCol
      5170 5177 13935 13940 10000 4
      48 1
      595 64 (b6p1_00_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_119 <|
  hr
private theorem b6p1_00_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_00_pPos b6p1_00_pNeg b6p1_00_pPosCol b6p1_00_pNegCol
      5170 5177 13935 13940 10000 4
      48 1
      1367 64 b6p1_00_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6p1_00_od4_140 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6p1_00_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1_00_pPos b6p1_00_pNeg b6p1_00_pPosCol b6p1_00_pNegCol
      5170 5177 13935 13940 10000 4
      48 1
      5 1 b6p1_00_od4_boxes = true :=
  b6p1_00_od4_ok_s0 <|
  b6p1_00_od4_ok_s1 <|
  b6p1_00_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
