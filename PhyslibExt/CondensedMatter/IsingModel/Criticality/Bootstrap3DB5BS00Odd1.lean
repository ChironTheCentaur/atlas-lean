/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BS00Core

/-!
# Mixed Odd Chunk 1 for `[0.517,0.5177]x[1.3915,1.392]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b5bs_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bs_00_od1_0 :
    b5bs_00_odBoxOk 1
      ⟨128, 129, 64, 46, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_1 :
    b5bs_00_odBoxOk 1
      ⟨129, 131, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_2 :
    b5bs_00_odBoxOk 1
      ⟨131, 135, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_3 :
    b5bs_00_odBoxOk 1
      ⟨135, 143, 64, 46, 11, 4, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_4 :
    b5bs_00_odBoxOk 1
      ⟨143, 151, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_5 :
    b5bs_00_odBoxOk 1
      ⟨151, 159, 64, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_6 :
    b5bs_00_odBoxOk 1
      ⟨159, 167, 64, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_7 :
    b5bs_00_odBoxOk 1
      ⟨167, 175, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_8 :
    b5bs_00_odBoxOk 1
      ⟨175, 183, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_9 :
    b5bs_00_odBoxOk 1
      ⟨183, 191, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_10 :
    b5bs_00_odBoxOk 1
      ⟨191, 199, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_11 :
    b5bs_00_odBoxOk 1
      ⟨199, 207, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_12 :
    b5bs_00_odBoxOk 1
      ⟨207, 215, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_13 :
    b5bs_00_odBoxOk 1
      ⟨215, 223, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_14 :
    b5bs_00_odBoxOk 1
      ⟨223, 231, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_15 :
    b5bs_00_odBoxOk 1
      ⟨231, 239, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_16 :
    b5bs_00_odBoxOk 1
      ⟨239, 247, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_17 :
    b5bs_00_odBoxOk 1
      ⟨247, 255, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_18 :
    b5bs_00_odBoxOk 1
      ⟨255, 263, 64, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_19 :
    b5bs_00_odBoxOk 1
      ⟨263, 271, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_20 :
    b5bs_00_odBoxOk 1
      ⟨271, 279, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_21 :
    b5bs_00_odBoxOk 1
      ⟨279, 287, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_22 :
    b5bs_00_odBoxOk 1
      ⟨287, 295, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_23 :
    b5bs_00_odBoxOk 1
      ⟨295, 303, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_24 :
    b5bs_00_odBoxOk 1
      ⟨303, 311, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_25 :
    b5bs_00_odBoxOk 1
      ⟨311, 319, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_26 :
    b5bs_00_odBoxOk 1
      ⟨319, 327, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_27 :
    b5bs_00_odBoxOk 1
      ⟨327, 335, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_28 :
    b5bs_00_odBoxOk 1
      ⟨335, 343, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_29 :
    b5bs_00_odBoxOk 1
      ⟨343, 351, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_30 :
    b5bs_00_odBoxOk 1
      ⟨351, 359, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_31 :
    b5bs_00_odBoxOk 1
      ⟨359, 367, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_32 :
    b5bs_00_odBoxOk 1
      ⟨367, 375, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_33 :
    b5bs_00_odBoxOk 1
      ⟨375, 383, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_34 :
    b5bs_00_odBoxOk 1
      ⟨383, 391, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_35 :
    b5bs_00_odBoxOk 1
      ⟨391, 399, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_36 :
    b5bs_00_odBoxOk 1
      ⟨399, 407, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_37 :
    b5bs_00_odBoxOk 1
      ⟨407, 415, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_38 :
    b5bs_00_odBoxOk 1
      ⟨415, 423, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_39 :
    b5bs_00_odBoxOk 1
      ⟨423, 431, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_40 :
    b5bs_00_odBoxOk 1
      ⟨431, 439, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_41 :
    b5bs_00_odBoxOk 1
      ⟨439, 447, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_42 :
    b5bs_00_odBoxOk 1
      ⟨447, 455, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_43 :
    b5bs_00_odBoxOk 1
      ⟨455, 463, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_44 :
    b5bs_00_odBoxOk 1
      ⟨463, 471, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_45 :
    b5bs_00_odBoxOk 1
      ⟨471, 479, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_46 :
    b5bs_00_odBoxOk 1
      ⟨479, 487, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_47 :
    b5bs_00_odBoxOk 1
      ⟨487, 495, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_48 :
    b5bs_00_odBoxOk 1
      ⟨495, 503, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_49 :
    b5bs_00_odBoxOk 1
      ⟨503, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_50 :
    b5bs_00_odBoxOk 1
      ⟨511, 519, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_51 :
    b5bs_00_odBoxOk 1
      ⟨519, 527, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_52 :
    b5bs_00_odBoxOk 1
      ⟨527, 535, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_53 :
    b5bs_00_odBoxOk 1
      ⟨535, 543, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_54 :
    b5bs_00_odBoxOk 1
      ⟨543, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_55 :
    b5bs_00_odBoxOk 1
      ⟨551, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_56 :
    b5bs_00_odBoxOk 1
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_57 :
    b5bs_00_odBoxOk 1
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_58 :
    b5bs_00_odBoxOk 1
      ⟨575, 583, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_59 :
    b5bs_00_odBoxOk 1
      ⟨583, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_60 :
    b5bs_00_odBoxOk 1
      ⟨591, 599, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_61 :
    b5bs_00_odBoxOk 1
      ⟨599, 607, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_62 :
    b5bs_00_odBoxOk 1
      ⟨607, 615, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_63 :
    b5bs_00_odBoxOk 1
      ⟨615, 623, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_64 :
    b5bs_00_odBoxOk 1
      ⟨623, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_65 :
    b5bs_00_odBoxOk 1
      ⟨627, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_66 :
    b5bs_00_odBoxOk 1
      ⟨631, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_67 :
    b5bs_00_odBoxOk 1
      ⟨635, 639, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_68 :
    b5bs_00_odBoxOk 1
      ⟨639, 643, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_69 :
    b5bs_00_odBoxOk 1
      ⟨643, 647, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_70 :
    b5bs_00_odBoxOk 1
      ⟨647, 651, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_71 :
    b5bs_00_odBoxOk 1
      ⟨651, 655, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_72 :
    b5bs_00_odBoxOk 1
      ⟨655, 659, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_73 :
    b5bs_00_odBoxOk 1
      ⟨659, 663, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_74 :
    b5bs_00_odBoxOk 1
      ⟨663, 667, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_75 :
    b5bs_00_odBoxOk 1
      ⟨667, 671, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_76 :
    b5bs_00_odBoxOk 1
      ⟨671, 675, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_77 :
    b5bs_00_odBoxOk 1
      ⟨675, 679, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_78 :
    b5bs_00_odBoxOk 1
      ⟨679, 683, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_79 :
    b5bs_00_odBoxOk 1
      ⟨683, 687, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_80 :
    b5bs_00_odBoxOk 1
      ⟨687, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_81 :
    b5bs_00_odBoxOk 1
      ⟨691, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_82 :
    b5bs_00_odBoxOk 1
      ⟨695, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_83 :
    b5bs_00_odBoxOk 1
      ⟨699, 707, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_84 :
    b5bs_00_odBoxOk 1
      ⟨707, 715, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_85 :
    b5bs_00_odBoxOk 1
      ⟨715, 723, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_86 :
    b5bs_00_odBoxOk 1
      ⟨723, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_87 :
    b5bs_00_odBoxOk 1
      ⟨731, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_88 :
    b5bs_00_odBoxOk 1
      ⟨739, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_89 :
    b5bs_00_odBoxOk 1
      ⟨747, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_90 :
    b5bs_00_odBoxOk 1
      ⟨755, 763, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_91 :
    b5bs_00_odBoxOk 1
      ⟨763, 771, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_92 :
    b5bs_00_odBoxOk 1
      ⟨771, 779, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_93 :
    b5bs_00_odBoxOk 1
      ⟨779, 787, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_94 :
    b5bs_00_odBoxOk 1
      ⟨787, 803, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_95 :
    b5bs_00_odBoxOk 1
      ⟨803, 819, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_96 :
    b5bs_00_odBoxOk 1
      ⟨819, 835, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_97 :
    b5bs_00_odBoxOk 1
      ⟨835, 851, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_98 :
    b5bs_00_odBoxOk 1
      ⟨851, 867, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_99 :
    b5bs_00_odBoxOk 1
      ⟨867, 883, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_100 :
    b5bs_00_odBoxOk 1
      ⟨883, 899, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_101 :
    b5bs_00_odBoxOk 1
      ⟨899, 915, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_102 :
    b5bs_00_odBoxOk 1
      ⟨915, 931, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_103 :
    b5bs_00_odBoxOk 1
      ⟨931, 947, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_104 :
    b5bs_00_odBoxOk 1
      ⟨947, 963, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_105 :
    b5bs_00_odBoxOk 1
      ⟨963, 995, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_106 :
    b5bs_00_odBoxOk 1
      ⟨995, 1027, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_107 :
    b5bs_00_odBoxOk 1
      ⟨1027, 1059, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_108 :
    b5bs_00_odBoxOk 1
      ⟨1059, 1091, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_109 :
    b5bs_00_odBoxOk 1
      ⟨1091, 1123, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_110 :
    b5bs_00_odBoxOk 1
      ⟨1123, 1155, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_111 :
    b5bs_00_odBoxOk 1
      ⟨1155, 1187, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_112 :
    b5bs_00_odBoxOk 1
      ⟨1187, 1219, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_113 :
    b5bs_00_odBoxOk 1
      ⟨1219, 1251, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_114 :
    b5bs_00_odBoxOk 1
      ⟨1251, 1283, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_115 :
    b5bs_00_odBoxOk 1
      ⟨1283, 1347, 64, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_116 :
    b5bs_00_odBoxOk 1
      ⟨1347, 1411, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_117 :
    b5bs_00_odBoxOk 1
      ⟨1411, 1475, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_118 :
    b5bs_00_odBoxOk 1
      ⟨1475, 1539, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_119 :
    b5bs_00_odBoxOk 1
      ⟨1539, 1603, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_120 :
    b5bs_00_odBoxOk 1
      ⟨1603, 1667, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_121 :
    b5bs_00_odBoxOk 1
      ⟨1667, 1731, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_122 :
    b5bs_00_odBoxOk 1
      ⟨1731, 1795, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_123 :
    b5bs_00_odBoxOk 1
      ⟨1795, 1859, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_124 :
    b5bs_00_odBoxOk 1
      ⟨1859, 1923, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_125 :
    b5bs_00_odBoxOk 1
      ⟨1923, 2051, 64, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_126 :
    b5bs_00_odBoxOk 1
      ⟨2051, 2179, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_127 :
    b5bs_00_odBoxOk 1
      ⟨2179, 2307, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_128 :
    b5bs_00_odBoxOk 1
      ⟨2307, 2435, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_129 :
    b5bs_00_odBoxOk 1
      ⟨2435, 2563, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_130 :
    b5bs_00_odBoxOk 1
      ⟨2563, 2691, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_131 :
    b5bs_00_odBoxOk 1
      ⟨2691, 2819, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_132 :
    b5bs_00_odBoxOk 1
      ⟨5638, 5891, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_133 :
    b5bs_00_odBoxOk 1
      ⟨5891, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_pPos b5bs_00_pNeg b5bs_00_pPosCol b5bs_00_pNegCol
      5170 5177 13915 13920 10000 1
      48 1
      591 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_pPos b5bs_00_pNeg b5bs_00_pPosCol b5bs_00_pNegCol
      5170 5177 13915 13920 10000 1
      48 1
      2 1 (b5bs_00_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_59 <|
  hr
private theorem b5bs_00_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_pPos b5bs_00_pNeg b5bs_00_pPosCol b5bs_00_pNegCol
      5170 5177 13915 13920 10000 1
      48 1
      1603 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_pPos b5bs_00_pNeg b5bs_00_pPosCol b5bs_00_pNegCol
      5170 5177 13915 13920 10000 1
      48 1
      591 64 (b5bs_00_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_119 <|
  hr
private theorem b5bs_00_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_pPos b5bs_00_pNeg b5bs_00_pPosCol b5bs_00_pNegCol
      5170 5177 13915 13920 10000 1
      48 1
      1603 64 b5bs_00_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od1_133 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bs_00_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_pPos b5bs_00_pNeg b5bs_00_pPosCol b5bs_00_pNegCol
      5170 5177 13915 13920 10000 1
      48 1
      2 1 b5bs_00_od1_boxes = true :=
  b5bs_00_od1_ok_s0 <|
  b5bs_00_od1_ok_s1 <|
  b5bs_00_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
