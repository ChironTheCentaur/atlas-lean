/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH02Core

/-!
# Mixed Odd Chunk 1 for `[0.517,0.5177]x[1.389875,1.390688]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b5bh_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_02_od1_0 :
    b5bh_02_odBoxOk 1
      ⟨128, 129, 64, 46, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_1 :
    b5bh_02_odBoxOk 1
      ⟨129, 131, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_2 :
    b5bh_02_odBoxOk 1
      ⟨131, 135, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_3 :
    b5bh_02_odBoxOk 1
      ⟨135, 143, 64, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_4 :
    b5bh_02_odBoxOk 1
      ⟨143, 151, 64, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_5 :
    b5bh_02_odBoxOk 1
      ⟨151, 159, 64, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_6 :
    b5bh_02_odBoxOk 1
      ⟨159, 167, 64, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_7 :
    b5bh_02_odBoxOk 1
      ⟨167, 175, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_8 :
    b5bh_02_odBoxOk 1
      ⟨175, 183, 64, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_9 :
    b5bh_02_odBoxOk 1
      ⟨183, 191, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_10 :
    b5bh_02_odBoxOk 1
      ⟨191, 199, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_11 :
    b5bh_02_odBoxOk 1
      ⟨199, 207, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_12 :
    b5bh_02_odBoxOk 1
      ⟨207, 215, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_13 :
    b5bh_02_odBoxOk 1
      ⟨215, 223, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_14 :
    b5bh_02_odBoxOk 1
      ⟨223, 231, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_15 :
    b5bh_02_odBoxOk 1
      ⟨231, 239, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_16 :
    b5bh_02_odBoxOk 1
      ⟨239, 247, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_17 :
    b5bh_02_odBoxOk 1
      ⟨247, 255, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_18 :
    b5bh_02_odBoxOk 1
      ⟨255, 263, 64, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_19 :
    b5bh_02_odBoxOk 1
      ⟨263, 271, 64, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_20 :
    b5bh_02_odBoxOk 1
      ⟨271, 279, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_21 :
    b5bh_02_odBoxOk 1
      ⟨279, 287, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_22 :
    b5bh_02_odBoxOk 1
      ⟨287, 295, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_23 :
    b5bh_02_odBoxOk 1
      ⟨295, 303, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_24 :
    b5bh_02_odBoxOk 1
      ⟨303, 311, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_25 :
    b5bh_02_odBoxOk 1
      ⟨311, 319, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_26 :
    b5bh_02_odBoxOk 1
      ⟨319, 327, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_27 :
    b5bh_02_odBoxOk 1
      ⟨327, 335, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_28 :
    b5bh_02_odBoxOk 1
      ⟨335, 343, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_29 :
    b5bh_02_odBoxOk 1
      ⟨343, 351, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_30 :
    b5bh_02_odBoxOk 1
      ⟨351, 359, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_31 :
    b5bh_02_odBoxOk 1
      ⟨359, 367, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_32 :
    b5bh_02_odBoxOk 1
      ⟨367, 375, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_33 :
    b5bh_02_odBoxOk 1
      ⟨375, 383, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_34 :
    b5bh_02_odBoxOk 1
      ⟨383, 391, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_35 :
    b5bh_02_odBoxOk 1
      ⟨391, 399, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_36 :
    b5bh_02_odBoxOk 1
      ⟨399, 407, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_37 :
    b5bh_02_odBoxOk 1
      ⟨407, 415, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_38 :
    b5bh_02_odBoxOk 1
      ⟨415, 423, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_39 :
    b5bh_02_odBoxOk 1
      ⟨423, 431, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_40 :
    b5bh_02_odBoxOk 1
      ⟨431, 439, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_41 :
    b5bh_02_odBoxOk 1
      ⟨439, 447, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_42 :
    b5bh_02_odBoxOk 1
      ⟨447, 455, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_43 :
    b5bh_02_odBoxOk 1
      ⟨455, 463, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_44 :
    b5bh_02_odBoxOk 1
      ⟨463, 471, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_45 :
    b5bh_02_odBoxOk 1
      ⟨471, 479, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_46 :
    b5bh_02_odBoxOk 1
      ⟨479, 487, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_47 :
    b5bh_02_odBoxOk 1
      ⟨487, 495, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_48 :
    b5bh_02_odBoxOk 1
      ⟨495, 503, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_49 :
    b5bh_02_odBoxOk 1
      ⟨503, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_50 :
    b5bh_02_odBoxOk 1
      ⟨511, 519, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_51 :
    b5bh_02_odBoxOk 1
      ⟨519, 527, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_52 :
    b5bh_02_odBoxOk 1
      ⟨527, 535, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_53 :
    b5bh_02_odBoxOk 1
      ⟨535, 543, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_54 :
    b5bh_02_odBoxOk 1
      ⟨543, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_55 :
    b5bh_02_odBoxOk 1
      ⟨551, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_56 :
    b5bh_02_odBoxOk 1
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_57 :
    b5bh_02_odBoxOk 1
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_58 :
    b5bh_02_odBoxOk 1
      ⟨575, 583, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_59 :
    b5bh_02_odBoxOk 1
      ⟨583, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_60 :
    b5bh_02_odBoxOk 1
      ⟨591, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_61 :
    b5bh_02_odBoxOk 1
      ⟨599, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_62 :
    b5bh_02_odBoxOk 1
      ⟨607, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_63 :
    b5bh_02_odBoxOk 1
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_64 :
    b5bh_02_odBoxOk 1
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_65 :
    b5bh_02_odBoxOk 1
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_66 :
    b5bh_02_odBoxOk 1
      ⟨639, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_67 :
    b5bh_02_odBoxOk 1
      ⟨647, 655, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_68 :
    b5bh_02_odBoxOk 1
      ⟨655, 663, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_69 :
    b5bh_02_odBoxOk 1
      ⟨663, 671, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_70 :
    b5bh_02_odBoxOk 1
      ⟨671, 679, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_71 :
    b5bh_02_odBoxOk 1
      ⟨679, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_72 :
    b5bh_02_odBoxOk 1
      ⟨687, 695, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_73 :
    b5bh_02_odBoxOk 1
      ⟨695, 703, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_74 :
    b5bh_02_odBoxOk 1
      ⟨703, 711, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_75 :
    b5bh_02_odBoxOk 1
      ⟨711, 719, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_76 :
    b5bh_02_odBoxOk 1
      ⟨719, 727, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_77 :
    b5bh_02_odBoxOk 1
      ⟨727, 735, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_78 :
    b5bh_02_odBoxOk 1
      ⟨735, 743, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_79 :
    b5bh_02_odBoxOk 1
      ⟨743, 751, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_80 :
    b5bh_02_odBoxOk 1
      ⟨751, 759, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_81 :
    b5bh_02_odBoxOk 1
      ⟨759, 767, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_82 :
    b5bh_02_odBoxOk 1
      ⟨767, 775, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_83 :
    b5bh_02_odBoxOk 1
      ⟨775, 783, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_84 :
    b5bh_02_odBoxOk 1
      ⟨783, 791, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_85 :
    b5bh_02_odBoxOk 1
      ⟨791, 799, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_86 :
    b5bh_02_odBoxOk 1
      ⟨799, 807, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_87 :
    b5bh_02_odBoxOk 1
      ⟨807, 823, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_88 :
    b5bh_02_odBoxOk 1
      ⟨823, 839, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_89 :
    b5bh_02_odBoxOk 1
      ⟨839, 855, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_90 :
    b5bh_02_odBoxOk 1
      ⟨855, 871, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_91 :
    b5bh_02_odBoxOk 1
      ⟨871, 887, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_92 :
    b5bh_02_odBoxOk 1
      ⟨887, 903, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_93 :
    b5bh_02_odBoxOk 1
      ⟨903, 919, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_94 :
    b5bh_02_odBoxOk 1
      ⟨919, 935, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_95 :
    b5bh_02_odBoxOk 1
      ⟨935, 951, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_96 :
    b5bh_02_odBoxOk 1
      ⟨951, 967, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_97 :
    b5bh_02_odBoxOk 1
      ⟨967, 999, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_98 :
    b5bh_02_odBoxOk 1
      ⟨999, 1031, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_99 :
    b5bh_02_odBoxOk 1
      ⟨1031, 1063, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_100 :
    b5bh_02_odBoxOk 1
      ⟨1063, 1095, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_101 :
    b5bh_02_odBoxOk 1
      ⟨1095, 1127, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_102 :
    b5bh_02_odBoxOk 1
      ⟨1127, 1159, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_103 :
    b5bh_02_odBoxOk 1
      ⟨1159, 1191, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_104 :
    b5bh_02_odBoxOk 1
      ⟨1191, 1223, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_105 :
    b5bh_02_odBoxOk 1
      ⟨1223, 1255, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_106 :
    b5bh_02_odBoxOk 1
      ⟨1255, 1287, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_107 :
    b5bh_02_odBoxOk 1
      ⟨1287, 1351, 64, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_108 :
    b5bh_02_odBoxOk 1
      ⟨1351, 1415, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_109 :
    b5bh_02_odBoxOk 1
      ⟨1415, 1479, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_110 :
    b5bh_02_odBoxOk 1
      ⟨1479, 1543, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_111 :
    b5bh_02_odBoxOk 1
      ⟨1543, 1607, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_112 :
    b5bh_02_odBoxOk 1
      ⟨1607, 1671, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_113 :
    b5bh_02_odBoxOk 1
      ⟨1671, 1735, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_114 :
    b5bh_02_odBoxOk 1
      ⟨1735, 1799, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_115 :
    b5bh_02_odBoxOk 1
      ⟨1799, 1863, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_116 :
    b5bh_02_odBoxOk 1
      ⟨1863, 1991, 64, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_117 :
    b5bh_02_odBoxOk 1
      ⟨1991, 2119, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_118 :
    b5bh_02_odBoxOk 1
      ⟨2119, 2247, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_119 :
    b5bh_02_odBoxOk 1
      ⟨2247, 2375, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_120 :
    b5bh_02_odBoxOk 1
      ⟨2375, 2503, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_121 :
    b5bh_02_odBoxOk 1
      ⟨2503, 2631, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_122 :
    b5bh_02_odBoxOk 1
      ⟨2631, 2759, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_123 :
    b5bh_02_odBoxOk 1
      ⟨2759, 2887, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_124 :
    b5bh_02_odBoxOk 1
      ⟨2887, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_02_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_02_pPos b5bh_02_pNeg b5bh_02_pPosCol b5bh_02_pNegCol
      41360 41416 111190 111255 80000 1
      48 1
      591 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_02_pPos b5bh_02_pNeg b5bh_02_pPosCol b5bh_02_pNegCol
      41360 41416 111190 111255 80000 1
      48 1
      2 1 (b5bh_02_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_59 <|
  hr
private theorem b5bh_02_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_02_pPos b5bh_02_pNeg b5bh_02_pPosCol b5bh_02_pNegCol
      41360 41416 111190 111255 80000 1
      48 1
      2375 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_02_pPos b5bh_02_pNeg b5bh_02_pPosCol b5bh_02_pNegCol
      41360 41416 111190 111255 80000 1
      48 1
      591 64 (b5bh_02_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_119 <|
  hr
private theorem b5bh_02_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_02_pPos b5bh_02_pNeg b5bh_02_pPosCol b5bh_02_pNegCol
      41360 41416 111190 111255 80000 1
      48 1
      2375 64 b5bh_02_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_02_od1_124 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_02_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_02_pPos b5bh_02_pNeg b5bh_02_pPosCol b5bh_02_pNegCol
      41360 41416 111190 111255 80000 1
      48 1
      2 1 b5bh_02_od1_boxes = true :=
  b5bh_02_od1_ok_s0 <|
  b5bh_02_od1_ok_s1 <|
  b5bh_02_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
