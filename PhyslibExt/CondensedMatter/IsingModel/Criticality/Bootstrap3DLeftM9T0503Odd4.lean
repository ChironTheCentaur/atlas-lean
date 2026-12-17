/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0503Core

/-!
# Mixed Odd Chunk 4 for `[0.515,0.516]x[1.3935,1.394]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t05_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_03_od4_0 :
    m9t05_03_odBoxOk 4
      ⟨320, 321, 64, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_1 :
    m9t05_03_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_2 :
    m9t05_03_odBoxOk 4
      ⟨323, 327, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_3 :
    m9t05_03_odBoxOk 4
      ⟨327, 331, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_4 :
    m9t05_03_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_5 :
    m9t05_03_odBoxOk 4
      ⟨339, 347, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_6 :
    m9t05_03_odBoxOk 4
      ⟨347, 355, 64, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_7 :
    m9t05_03_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_8 :
    m9t05_03_odBoxOk 4
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_9 :
    m9t05_03_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_10 :
    m9t05_03_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_11 :
    m9t05_03_odBoxOk 4
      ⟨371, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_12 :
    m9t05_03_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_13 :
    m9t05_03_odBoxOk 4
      ⟨377, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_14 :
    m9t05_03_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_15 :
    m9t05_03_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_16 :
    m9t05_03_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_17 :
    m9t05_03_odBoxOk 4
      ⟨385, 387, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_18 :
    m9t05_03_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_19 :
    m9t05_03_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_20 :
    m9t05_03_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_21 :
    m9t05_03_odBoxOk 4
      ⟨390, 391, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_22 :
    m9t05_03_odBoxOk 4
      ⟨391, 392, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_23 :
    m9t05_03_odBoxOk 4
      ⟨392, 393, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_24 :
    m9t05_03_odBoxOk 4
      ⟨393, 394, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_25 :
    m9t05_03_odBoxOk 4
      ⟨394, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_26 :
    m9t05_03_odBoxOk 4
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_27 :
    m9t05_03_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_28 :
    m9t05_03_odBoxOk 4
      ⟨397, 399, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_29 :
    m9t05_03_odBoxOk 4
      ⟨399, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_30 :
    m9t05_03_odBoxOk 4
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_31 :
    m9t05_03_odBoxOk 4
      ⟨403, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_32 :
    m9t05_03_odBoxOk 4
      ⟨405, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_33 :
    m9t05_03_odBoxOk 4
      ⟨407, 411, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_34 :
    m9t05_03_odBoxOk 4
      ⟨411, 415, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_35 :
    m9t05_03_odBoxOk 4
      ⟨415, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_36 :
    m9t05_03_odBoxOk 4
      ⟨419, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_37 :
    m9t05_03_odBoxOk 4
      ⟨423, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_38 :
    m9t05_03_odBoxOk 4
      ⟨427, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_39 :
    m9t05_03_odBoxOk 4
      ⟨431, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_40 :
    m9t05_03_odBoxOk 4
      ⟨435, 443, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_41 :
    m9t05_03_odBoxOk 4
      ⟨443, 451, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_42 :
    m9t05_03_odBoxOk 4
      ⟨451, 459, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_43 :
    m9t05_03_odBoxOk 4
      ⟨459, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_44 :
    m9t05_03_odBoxOk 4
      ⟨467, 475, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_45 :
    m9t05_03_odBoxOk 4
      ⟨475, 483, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_46 :
    m9t05_03_odBoxOk 4
      ⟨483, 491, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_47 :
    m9t05_03_odBoxOk 4
      ⟨491, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_48 :
    m9t05_03_odBoxOk 4
      ⟨499, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_49 :
    m9t05_03_odBoxOk 4
      ⟨507, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_50 :
    m9t05_03_odBoxOk 4
      ⟨515, 523, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_51 :
    m9t05_03_odBoxOk 4
      ⟨523, 531, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_52 :
    m9t05_03_odBoxOk 4
      ⟨531, 539, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_53 :
    m9t05_03_odBoxOk 4
      ⟨539, 547, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_54 :
    m9t05_03_odBoxOk 4
      ⟨547, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_55 :
    m9t05_03_odBoxOk 4
      ⟨555, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_56 :
    m9t05_03_odBoxOk 4
      ⟨563, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_57 :
    m9t05_03_odBoxOk 4
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_58 :
    m9t05_03_odBoxOk 4
      ⟨579, 587, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_59 :
    m9t05_03_odBoxOk 4
      ⟨587, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_60 :
    m9t05_03_odBoxOk 4
      ⟨595, 603, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_61 :
    m9t05_03_odBoxOk 4
      ⟨603, 611, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_62 :
    m9t05_03_odBoxOk 4
      ⟨611, 619, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_63 :
    m9t05_03_odBoxOk 4
      ⟨619, 627, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_64 :
    m9t05_03_odBoxOk 4
      ⟨627, 635, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_65 :
    m9t05_03_odBoxOk 4
      ⟨635, 639, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_66 :
    m9t05_03_odBoxOk 4
      ⟨639, 643, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_67 :
    m9t05_03_odBoxOk 4
      ⟨643, 647, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_68 :
    m9t05_03_odBoxOk 4
      ⟨647, 651, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_69 :
    m9t05_03_odBoxOk 4
      ⟨651, 655, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_70 :
    m9t05_03_odBoxOk 4
      ⟨655, 659, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_71 :
    m9t05_03_odBoxOk 4
      ⟨659, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_72 :
    m9t05_03_odBoxOk 4
      ⟨663, 667, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_73 :
    m9t05_03_odBoxOk 4
      ⟨667, 671, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_74 :
    m9t05_03_odBoxOk 4
      ⟨671, 673, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_75 :
    m9t05_03_odBoxOk 4
      ⟨673, 675, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_76 :
    m9t05_03_odBoxOk 4
      ⟨675, 677, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_77 :
    m9t05_03_odBoxOk 4
      ⟨677, 679, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_78 :
    m9t05_03_odBoxOk 4
      ⟨679, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_79 :
    m9t05_03_odBoxOk 4
      ⟨681, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_80 :
    m9t05_03_odBoxOk 4
      ⟨683, 685, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_81 :
    m9t05_03_odBoxOk 4
      ⟨685, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_82 :
    m9t05_03_odBoxOk 4
      ⟨687, 689, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_83 :
    m9t05_03_odBoxOk 4
      ⟨689, 691, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_84 :
    m9t05_03_odBoxOk 4
      ⟨691, 693, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_85 :
    m9t05_03_odBoxOk 4
      ⟨693, 697, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_86 :
    m9t05_03_odBoxOk 4
      ⟨697, 701, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_87 :
    m9t05_03_odBoxOk 4
      ⟨701, 705, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_88 :
    m9t05_03_odBoxOk 4
      ⟨705, 709, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_89 :
    m9t05_03_odBoxOk 4
      ⟨709, 713, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_90 :
    m9t05_03_odBoxOk 4
      ⟨713, 717, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_91 :
    m9t05_03_odBoxOk 4
      ⟨717, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_92 :
    m9t05_03_odBoxOk 4
      ⟨721, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_93 :
    m9t05_03_odBoxOk 4
      ⟨725, 733, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_94 :
    m9t05_03_odBoxOk 4
      ⟨733, 741, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_95 :
    m9t05_03_odBoxOk 4
      ⟨741, 749, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_96 :
    m9t05_03_odBoxOk 4
      ⟨749, 757, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_97 :
    m9t05_03_odBoxOk 4
      ⟨757, 765, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_98 :
    m9t05_03_odBoxOk 4
      ⟨765, 773, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_99 :
    m9t05_03_odBoxOk 4
      ⟨773, 781, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_100 :
    m9t05_03_odBoxOk 4
      ⟨781, 789, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_101 :
    m9t05_03_odBoxOk 4
      ⟨789, 797, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_102 :
    m9t05_03_odBoxOk 4
      ⟨797, 813, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_103 :
    m9t05_03_odBoxOk 4
      ⟨813, 829, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_104 :
    m9t05_03_odBoxOk 4
      ⟨829, 845, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_105 :
    m9t05_03_odBoxOk 4
      ⟨845, 861, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_106 :
    m9t05_03_odBoxOk 4
      ⟨861, 877, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_107 :
    m9t05_03_odBoxOk 4
      ⟨877, 893, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_108 :
    m9t05_03_odBoxOk 4
      ⟨893, 909, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_109 :
    m9t05_03_odBoxOk 4
      ⟨909, 925, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_110 :
    m9t05_03_odBoxOk 4
      ⟨925, 941, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_111 :
    m9t05_03_odBoxOk 4
      ⟨941, 957, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_112 :
    m9t05_03_odBoxOk 4
      ⟨957, 989, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_113 :
    m9t05_03_odBoxOk 4
      ⟨989, 1021, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_114 :
    m9t05_03_odBoxOk 4
      ⟨1021, 1053, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_115 :
    m9t05_03_odBoxOk 4
      ⟨1053, 1085, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_116 :
    m9t05_03_odBoxOk 4
      ⟨1085, 1117, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_117 :
    m9t05_03_odBoxOk 4
      ⟨1117, 1149, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_118 :
    m9t05_03_odBoxOk 4
      ⟨1149, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_119 :
    m9t05_03_odBoxOk 4
      ⟨1181, 1213, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_120 :
    m9t05_03_odBoxOk 4
      ⟨1213, 1245, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_121 :
    m9t05_03_odBoxOk 4
      ⟨1245, 1277, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_122 :
    m9t05_03_odBoxOk 4
      ⟨1277, 1309, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_123 :
    m9t05_03_odBoxOk 4
      ⟨1309, 1341, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_124 :
    m9t05_03_odBoxOk 4
      ⟨1341, 1405, 64, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_125 :
    m9t05_03_odBoxOk 4
      ⟨1405, 1469, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_126 :
    m9t05_03_odBoxOk 4
      ⟨1469, 1533, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_127 :
    m9t05_03_odBoxOk 4
      ⟨1533, 1597, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_128 :
    m9t05_03_odBoxOk 4
      ⟨1597, 1661, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_129 :
    m9t05_03_odBoxOk 4
      ⟨1661, 1725, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_130 :
    m9t05_03_odBoxOk 4
      ⟨1725, 1789, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_131 :
    m9t05_03_odBoxOk 4
      ⟨1789, 1853, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_132 :
    m9t05_03_odBoxOk 4
      ⟨1853, 1917, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_133 :
    m9t05_03_odBoxOk 4
      ⟨1917, 1981, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_134 :
    m9t05_03_odBoxOk 4
      ⟨1981, 2045, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_135 :
    m9t05_03_odBoxOk 4
      ⟨2045, 2109, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_136 :
    m9t05_03_odBoxOk 4
      ⟨2109, 2173, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_137 :
    m9t05_03_odBoxOk 4
      ⟨2173, 2237, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_138 :
    m9t05_03_odBoxOk 4
      ⟨2237, 2365, 64, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_139 :
    m9t05_03_odBoxOk 4
      ⟨2365, 2493, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_140 :
    m9t05_03_odBoxOk 4
      ⟨2493, 2621, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_141 :
    m9t05_03_odBoxOk 4
      ⟨2621, 2749, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_142 :
    m9t05_03_odBoxOk 4
      ⟨2749, 2877, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_143 :
    m9t05_03_odBoxOk 4
      ⟨5754, 5949, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_144 :
    m9t05_03_odBoxOk 4
      ⟨5949, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_03_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_pPos m9t05_03_pNeg m9t05_03_pPosCol m9t05_03_pNegCol
      1030 1032 2787 2788 2000 4
      48 1
      595 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_pPos m9t05_03_pNeg m9t05_03_pPosCol m9t05_03_pNegCol
      1030 1032 2787 2788 2000 4
      48 1
      5 1 (m9t05_03_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_59 <|
  hr
private theorem m9t05_03_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_pPos m9t05_03_pNeg m9t05_03_pPosCol m9t05_03_pNegCol
      1030 1032 2787 2788 2000 4
      48 1
      1213 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_pPos m9t05_03_pNeg m9t05_03_pPosCol m9t05_03_pNegCol
      1030 1032 2787 2788 2000 4
      48 1
      595 64 (m9t05_03_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_119 <|
  hr
private theorem m9t05_03_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_pPos m9t05_03_pNeg m9t05_03_pPosCol m9t05_03_pNegCol
      1030 1032 2787 2788 2000 4
      48 1
      1213 64 m9t05_03_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_03_od4_144 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t05_03_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_03_pPos m9t05_03_pNeg m9t05_03_pPosCol m9t05_03_pNegCol
      1030 1032 2787 2788 2000 4
      48 1
      5 1 m9t05_03_od4_boxes = true :=
  m9t05_03_od4_ok_s0 <|
  m9t05_03_od4_ok_s1 <|
  m9t05_03_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
