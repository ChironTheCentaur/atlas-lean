/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T04U00Core

/-!
# Mixed Odd Chunk 4 for `[0.516,0.5165]x[1.392,1.39225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t04u_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04u_00_od4_0 :
    m9t04u_00_odBoxOk 4
      ⟨320, 321, 64, 43, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_1 :
    m9t04u_00_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_2 :
    m9t04u_00_odBoxOk 4
      ⟨323, 327, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_3 :
    m9t04u_00_odBoxOk 4
      ⟨327, 331, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_4 :
    m9t04u_00_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_5 :
    m9t04u_00_odBoxOk 4
      ⟨339, 347, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_6 :
    m9t04u_00_odBoxOk 4
      ⟨347, 355, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_7 :
    m9t04u_00_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_8 :
    m9t04u_00_odBoxOk 4
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_9 :
    m9t04u_00_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_10 :
    m9t04u_00_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_11 :
    m9t04u_00_odBoxOk 4
      ⟨371, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_12 :
    m9t04u_00_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_13 :
    m9t04u_00_odBoxOk 4
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_14 :
    m9t04u_00_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_15 :
    m9t04u_00_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_16 :
    m9t04u_00_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_17 :
    m9t04u_00_odBoxOk 4
      ⟨385, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_18 :
    m9t04u_00_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_19 :
    m9t04u_00_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_20 :
    m9t04u_00_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_21 :
    m9t04u_00_odBoxOk 4
      ⟨390, 391, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_22 :
    m9t04u_00_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_23 :
    m9t04u_00_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_24 :
    m9t04u_00_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_25 :
    m9t04u_00_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_26 :
    m9t04u_00_odBoxOk 4
      ⟨393, 394, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_27 :
    m9t04u_00_odBoxOk 4
      ⟨394, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_28 :
    m9t04u_00_odBoxOk 4
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_29 :
    m9t04u_00_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_30 :
    m9t04u_00_odBoxOk 4
      ⟨397, 399, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_31 :
    m9t04u_00_odBoxOk 4
      ⟨399, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_32 :
    m9t04u_00_odBoxOk 4
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_33 :
    m9t04u_00_odBoxOk 4
      ⟨403, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_34 :
    m9t04u_00_odBoxOk 4
      ⟨405, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_35 :
    m9t04u_00_odBoxOk 4
      ⟨407, 411, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_36 :
    m9t04u_00_odBoxOk 4
      ⟨411, 415, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_37 :
    m9t04u_00_odBoxOk 4
      ⟨415, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_38 :
    m9t04u_00_odBoxOk 4
      ⟨419, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_39 :
    m9t04u_00_odBoxOk 4
      ⟨423, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_40 :
    m9t04u_00_odBoxOk 4
      ⟨427, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_41 :
    m9t04u_00_odBoxOk 4
      ⟨431, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_42 :
    m9t04u_00_odBoxOk 4
      ⟨435, 443, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_43 :
    m9t04u_00_odBoxOk 4
      ⟨443, 451, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_44 :
    m9t04u_00_odBoxOk 4
      ⟨451, 459, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_45 :
    m9t04u_00_odBoxOk 4
      ⟨459, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_46 :
    m9t04u_00_odBoxOk 4
      ⟨467, 475, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_47 :
    m9t04u_00_odBoxOk 4
      ⟨475, 483, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_48 :
    m9t04u_00_odBoxOk 4
      ⟨483, 491, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_49 :
    m9t04u_00_odBoxOk 4
      ⟨491, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_50 :
    m9t04u_00_odBoxOk 4
      ⟨499, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_51 :
    m9t04u_00_odBoxOk 4
      ⟨507, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_52 :
    m9t04u_00_odBoxOk 4
      ⟨515, 523, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_53 :
    m9t04u_00_odBoxOk 4
      ⟨523, 531, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_54 :
    m9t04u_00_odBoxOk 4
      ⟨531, 539, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_55 :
    m9t04u_00_odBoxOk 4
      ⟨539, 547, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_56 :
    m9t04u_00_odBoxOk 4
      ⟨547, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_57 :
    m9t04u_00_odBoxOk 4
      ⟨555, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_58 :
    m9t04u_00_odBoxOk 4
      ⟨563, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_59 :
    m9t04u_00_odBoxOk 4
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_60 :
    m9t04u_00_odBoxOk 4
      ⟨579, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_61 :
    m9t04u_00_odBoxOk 4
      ⟨587, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_62 :
    m9t04u_00_odBoxOk 4
      ⟨595, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_63 :
    m9t04u_00_odBoxOk 4
      ⟨603, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_64 :
    m9t04u_00_odBoxOk 4
      ⟨611, 619, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_65 :
    m9t04u_00_odBoxOk 4
      ⟨619, 627, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_66 :
    m9t04u_00_odBoxOk 4
      ⟨627, 635, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_67 :
    m9t04u_00_odBoxOk 4
      ⟨635, 643, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_68 :
    m9t04u_00_odBoxOk 4
      ⟨643, 651, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_69 :
    m9t04u_00_odBoxOk 4
      ⟨651, 659, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_70 :
    m9t04u_00_odBoxOk 4
      ⟨659, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_71 :
    m9t04u_00_odBoxOk 4
      ⟨663, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_72 :
    m9t04u_00_odBoxOk 4
      ⟨667, 671, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_73 :
    m9t04u_00_odBoxOk 4
      ⟨671, 675, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_74 :
    m9t04u_00_odBoxOk 4
      ⟨675, 679, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_75 :
    m9t04u_00_odBoxOk 4
      ⟨679, 683, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_76 :
    m9t04u_00_odBoxOk 4
      ⟨683, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_77 :
    m9t04u_00_odBoxOk 4
      ⟨687, 691, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_78 :
    m9t04u_00_odBoxOk 4
      ⟨691, 695, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_79 :
    m9t04u_00_odBoxOk 4
      ⟨695, 699, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_80 :
    m9t04u_00_odBoxOk 4
      ⟨699, 703, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_81 :
    m9t04u_00_odBoxOk 4
      ⟨703, 707, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_82 :
    m9t04u_00_odBoxOk 4
      ⟨707, 711, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_83 :
    m9t04u_00_odBoxOk 4
      ⟨711, 713, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_84 :
    m9t04u_00_odBoxOk 4
      ⟨713, 715, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_85 :
    m9t04u_00_odBoxOk 4
      ⟨715, 717, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_86 :
    m9t04u_00_odBoxOk 4
      ⟨717, 721, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_87 :
    m9t04u_00_odBoxOk 4
      ⟨721, 725, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_88 :
    m9t04u_00_odBoxOk 4
      ⟨725, 729, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_89 :
    m9t04u_00_odBoxOk 4
      ⟨729, 733, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_90 :
    m9t04u_00_odBoxOk 4
      ⟨733, 737, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_91 :
    m9t04u_00_odBoxOk 4
      ⟨737, 741, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_92 :
    m9t04u_00_odBoxOk 4
      ⟨741, 745, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_93 :
    m9t04u_00_odBoxOk 4
      ⟨745, 749, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_94 :
    m9t04u_00_odBoxOk 4
      ⟨749, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_95 :
    m9t04u_00_odBoxOk 4
      ⟨753, 757, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_96 :
    m9t04u_00_odBoxOk 4
      ⟨757, 761, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_97 :
    m9t04u_00_odBoxOk 4
      ⟨761, 769, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_98 :
    m9t04u_00_odBoxOk 4
      ⟨769, 777, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_99 :
    m9t04u_00_odBoxOk 4
      ⟨777, 785, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_100 :
    m9t04u_00_odBoxOk 4
      ⟨785, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_101 :
    m9t04u_00_odBoxOk 4
      ⟨793, 801, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_102 :
    m9t04u_00_odBoxOk 4
      ⟨801, 809, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_103 :
    m9t04u_00_odBoxOk 4
      ⟨809, 817, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_104 :
    m9t04u_00_odBoxOk 4
      ⟨817, 825, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_105 :
    m9t04u_00_odBoxOk 4
      ⟨825, 833, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_106 :
    m9t04u_00_odBoxOk 4
      ⟨833, 841, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_107 :
    m9t04u_00_odBoxOk 4
      ⟨841, 857, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_108 :
    m9t04u_00_odBoxOk 4
      ⟨857, 873, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_109 :
    m9t04u_00_odBoxOk 4
      ⟨873, 889, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_110 :
    m9t04u_00_odBoxOk 4
      ⟨889, 905, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_111 :
    m9t04u_00_odBoxOk 4
      ⟨905, 921, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_112 :
    m9t04u_00_odBoxOk 4
      ⟨921, 937, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_113 :
    m9t04u_00_odBoxOk 4
      ⟨937, 953, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_114 :
    m9t04u_00_odBoxOk 4
      ⟨953, 969, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_115 :
    m9t04u_00_odBoxOk 4
      ⟨969, 985, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_116 :
    m9t04u_00_odBoxOk 4
      ⟨985, 1001, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_117 :
    m9t04u_00_odBoxOk 4
      ⟨1001, 1017, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_118 :
    m9t04u_00_odBoxOk 4
      ⟨1017, 1033, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_119 :
    m9t04u_00_odBoxOk 4
      ⟨1033, 1065, 64, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_120 :
    m9t04u_00_odBoxOk 4
      ⟨1065, 1097, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_121 :
    m9t04u_00_odBoxOk 4
      ⟨1097, 1129, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_122 :
    m9t04u_00_odBoxOk 4
      ⟨1129, 1161, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_123 :
    m9t04u_00_odBoxOk 4
      ⟨1161, 1193, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_124 :
    m9t04u_00_odBoxOk 4
      ⟨1193, 1225, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_125 :
    m9t04u_00_odBoxOk 4
      ⟨1225, 1257, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_126 :
    m9t04u_00_odBoxOk 4
      ⟨1257, 1289, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_127 :
    m9t04u_00_odBoxOk 4
      ⟨1289, 1321, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_128 :
    m9t04u_00_odBoxOk 4
      ⟨1321, 1353, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_129 :
    m9t04u_00_odBoxOk 4
      ⟨1353, 1385, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_130 :
    m9t04u_00_odBoxOk 4
      ⟨1385, 1417, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_131 :
    m9t04u_00_odBoxOk 4
      ⟨1417, 1449, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_132 :
    m9t04u_00_odBoxOk 4
      ⟨1449, 1481, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_133 :
    m9t04u_00_odBoxOk 4
      ⟨1481, 1545, 64, 25, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_134 :
    m9t04u_00_odBoxOk 4
      ⟨1545, 1609, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_135 :
    m9t04u_00_odBoxOk 4
      ⟨1609, 1673, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_136 :
    m9t04u_00_odBoxOk 4
      ⟨1673, 1737, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_137 :
    m9t04u_00_odBoxOk 4
      ⟨1737, 1801, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_138 :
    m9t04u_00_odBoxOk 4
      ⟨1801, 1865, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_139 :
    m9t04u_00_odBoxOk 4
      ⟨1865, 1929, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_140 :
    m9t04u_00_odBoxOk 4
      ⟨1929, 1993, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_141 :
    m9t04u_00_odBoxOk 4
      ⟨1993, 2057, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_142 :
    m9t04u_00_odBoxOk 4
      ⟨2057, 2121, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_143 :
    m9t04u_00_odBoxOk 4
      ⟨2121, 2185, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_144 :
    m9t04u_00_odBoxOk 4
      ⟨2185, 2249, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_145 :
    m9t04u_00_odBoxOk 4
      ⟨2249, 2313, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_146 :
    m9t04u_00_odBoxOk 4
      ⟨2313, 2377, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_147 :
    m9t04u_00_odBoxOk 4
      ⟨2377, 2441, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_148 :
    m9t04u_00_odBoxOk 4
      ⟨2441, 2569, 64, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_149 :
    m9t04u_00_odBoxOk 4
      ⟨2569, 2697, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_150 :
    m9t04u_00_odBoxOk 4
      ⟨2697, 2825, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_151 :
    m9t04u_00_odBoxOk 4
      ⟨5650, 5897, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_152 :
    m9t04u_00_odBoxOk 4
      ⟨5897, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04u_00_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_00_pPos m9t04u_00_pNeg m9t04u_00_pPosCol m9t04u_00_pNegCol
      2064 2066 5568 5569 4000 4
      48 1
      579 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_00_pPos m9t04u_00_pNeg m9t04u_00_pPosCol m9t04u_00_pNegCol
      2064 2066 5568 5569 4000 4
      48 1
      5 1 (m9t04u_00_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_59 <|
  hr
private theorem m9t04u_00_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_00_pPos m9t04u_00_pNeg m9t04u_00_pPosCol m9t04u_00_pNegCol
      2064 2066 5568 5569 4000 4
      48 1
      1065 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_00_pPos m9t04u_00_pNeg m9t04u_00_pPosCol m9t04u_00_pNegCol
      2064 2066 5568 5569 4000 4
      48 1
      579 64 (m9t04u_00_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_119 <|
  hr
private theorem m9t04u_00_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_00_pPos m9t04u_00_pNeg m9t04u_00_pPosCol m9t04u_00_pNegCol
      2064 2066 5568 5569 4000 4
      48 1
      1065 64 m9t04u_00_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04u_00_od4_152 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t04u_00_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04u_00_pPos m9t04u_00_pNeg m9t04u_00_pPosCol m9t04u_00_pNegCol
      2064 2066 5568 5569 4000 4
      48 1
      5 1 m9t04u_00_od4_boxes = true :=
  m9t04u_00_od4_ok_s0 <|
  m9t04u_00_od4_ok_s1 <|
  m9t04u_00_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
