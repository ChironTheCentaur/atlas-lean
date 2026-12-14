/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ03Core

/-!
# Mixed Odd Chunk 1 for `[0.517,0.51735]x[1.3964,1.3966]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b6rq_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rq_03_od1_0 :
    b6rq_03_odBoxOk 1
      ⟨128, 129, 64, 46, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_1 :
    b6rq_03_odBoxOk 1
      ⟨129, 131, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_2 :
    b6rq_03_odBoxOk 1
      ⟨131, 135, 64, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_3 :
    b6rq_03_odBoxOk 1
      ⟨135, 143, 64, 46, 10, 4, true⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_4 :
    b6rq_03_odBoxOk 1
      ⟨143, 151, 64, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_5 :
    b6rq_03_odBoxOk 1
      ⟨151, 159, 64, 46, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_6 :
    b6rq_03_odBoxOk 1
      ⟨159, 167, 64, 46, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_7 :
    b6rq_03_odBoxOk 1
      ⟨167, 175, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_8 :
    b6rq_03_odBoxOk 1
      ⟨175, 183, 64, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_9 :
    b6rq_03_odBoxOk 1
      ⟨183, 191, 64, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_10 :
    b6rq_03_odBoxOk 1
      ⟨191, 199, 64, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_11 :
    b6rq_03_odBoxOk 1
      ⟨199, 207, 64, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_12 :
    b6rq_03_odBoxOk 1
      ⟨207, 215, 64, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_13 :
    b6rq_03_odBoxOk 1
      ⟨215, 223, 64, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_14 :
    b6rq_03_odBoxOk 1
      ⟨223, 231, 64, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_15 :
    b6rq_03_odBoxOk 1
      ⟨231, 239, 64, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_16 :
    b6rq_03_odBoxOk 1
      ⟨239, 247, 64, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_17 :
    b6rq_03_odBoxOk 1
      ⟨247, 255, 64, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_18 :
    b6rq_03_odBoxOk 1
      ⟨255, 263, 64, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_19 :
    b6rq_03_odBoxOk 1
      ⟨263, 271, 64, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_20 :
    b6rq_03_odBoxOk 1
      ⟨271, 279, 64, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_21 :
    b6rq_03_odBoxOk 1
      ⟨279, 287, 64, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_22 :
    b6rq_03_odBoxOk 1
      ⟨287, 295, 64, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_23 :
    b6rq_03_odBoxOk 1
      ⟨295, 311, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_24 :
    b6rq_03_odBoxOk 1
      ⟨311, 327, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_25 :
    b6rq_03_odBoxOk 1
      ⟨327, 343, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_26 :
    b6rq_03_odBoxOk 1
      ⟨343, 359, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_27 :
    b6rq_03_odBoxOk 1
      ⟨359, 375, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_28 :
    b6rq_03_odBoxOk 1
      ⟨375, 391, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_29 :
    b6rq_03_odBoxOk 1
      ⟨391, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_30 :
    b6rq_03_odBoxOk 1
      ⟨407, 415, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_31 :
    b6rq_03_odBoxOk 1
      ⟨415, 423, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_32 :
    b6rq_03_odBoxOk 1
      ⟨423, 431, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_33 :
    b6rq_03_odBoxOk 1
      ⟨431, 439, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_34 :
    b6rq_03_odBoxOk 1
      ⟨439, 447, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_35 :
    b6rq_03_odBoxOk 1
      ⟨447, 455, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_36 :
    b6rq_03_odBoxOk 1
      ⟨455, 463, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_37 :
    b6rq_03_odBoxOk 1
      ⟨463, 471, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_38 :
    b6rq_03_odBoxOk 1
      ⟨471, 479, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_39 :
    b6rq_03_odBoxOk 1
      ⟨479, 487, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_40 :
    b6rq_03_odBoxOk 1
      ⟨487, 495, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_41 :
    b6rq_03_odBoxOk 1
      ⟨495, 503, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_42 :
    b6rq_03_odBoxOk 1
      ⟨503, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_43 :
    b6rq_03_odBoxOk 1
      ⟨511, 519, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_44 :
    b6rq_03_odBoxOk 1
      ⟨519, 527, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_45 :
    b6rq_03_odBoxOk 1
      ⟨527, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_46 :
    b6rq_03_odBoxOk 1
      ⟨535, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_47 :
    b6rq_03_odBoxOk 1
      ⟨543, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_48 :
    b6rq_03_odBoxOk 1
      ⟨551, 559, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_49 :
    b6rq_03_odBoxOk 1
      ⟨559, 567, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_50 :
    b6rq_03_odBoxOk 1
      ⟨567, 575, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_51 :
    b6rq_03_odBoxOk 1
      ⟨575, 583, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_52 :
    b6rq_03_odBoxOk 1
      ⟨583, 587, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_53 :
    b6rq_03_odBoxOk 1
      ⟨587, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_54 :
    b6rq_03_odBoxOk 1
      ⟨591, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_55 :
    b6rq_03_odBoxOk 1
      ⟨595, 599, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_56 :
    b6rq_03_odBoxOk 1
      ⟨599, 603, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_57 :
    b6rq_03_odBoxOk 1
      ⟨603, 607, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_58 :
    b6rq_03_odBoxOk 1
      ⟨607, 611, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_59 :
    b6rq_03_odBoxOk 1
      ⟨611, 615, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_60 :
    b6rq_03_odBoxOk 1
      ⟨615, 619, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_61 :
    b6rq_03_odBoxOk 1
      ⟨619, 623, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_62 :
    b6rq_03_odBoxOk 1
      ⟨623, 627, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_63 :
    b6rq_03_odBoxOk 1
      ⟨627, 631, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_64 :
    b6rq_03_odBoxOk 1
      ⟨631, 635, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_65 :
    b6rq_03_odBoxOk 1
      ⟨635, 639, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_66 :
    b6rq_03_odBoxOk 1
      ⟨639, 643, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_67 :
    b6rq_03_odBoxOk 1
      ⟨643, 647, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_68 :
    b6rq_03_odBoxOk 1
      ⟨647, 651, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_69 :
    b6rq_03_odBoxOk 1
      ⟨651, 655, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_70 :
    b6rq_03_odBoxOk 1
      ⟨655, 659, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_71 :
    b6rq_03_odBoxOk 1
      ⟨659, 667, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_72 :
    b6rq_03_odBoxOk 1
      ⟨667, 675, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_73 :
    b6rq_03_odBoxOk 1
      ⟨675, 683, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_74 :
    b6rq_03_odBoxOk 1
      ⟨683, 691, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_75 :
    b6rq_03_odBoxOk 1
      ⟨691, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_76 :
    b6rq_03_odBoxOk 1
      ⟨699, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_77 :
    b6rq_03_odBoxOk 1
      ⟨707, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_78 :
    b6rq_03_odBoxOk 1
      ⟨715, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_79 :
    b6rq_03_odBoxOk 1
      ⟨723, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_80 :
    b6rq_03_odBoxOk 1
      ⟨731, 739, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_81 :
    b6rq_03_odBoxOk 1
      ⟨739, 755, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_82 :
    b6rq_03_odBoxOk 1
      ⟨755, 771, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_83 :
    b6rq_03_odBoxOk 1
      ⟨771, 787, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_84 :
    b6rq_03_odBoxOk 1
      ⟨787, 803, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_85 :
    b6rq_03_odBoxOk 1
      ⟨803, 819, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_86 :
    b6rq_03_odBoxOk 1
      ⟨819, 835, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_87 :
    b6rq_03_odBoxOk 1
      ⟨835, 851, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_88 :
    b6rq_03_odBoxOk 1
      ⟨851, 867, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_89 :
    b6rq_03_odBoxOk 1
      ⟨867, 883, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_90 :
    b6rq_03_odBoxOk 1
      ⟨883, 899, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_91 :
    b6rq_03_odBoxOk 1
      ⟨899, 915, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_92 :
    b6rq_03_odBoxOk 1
      ⟨915, 931, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_93 :
    b6rq_03_odBoxOk 1
      ⟨931, 963, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_94 :
    b6rq_03_odBoxOk 1
      ⟨963, 995, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_95 :
    b6rq_03_odBoxOk 1
      ⟨995, 1027, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_96 :
    b6rq_03_odBoxOk 1
      ⟨1027, 1059, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_97 :
    b6rq_03_odBoxOk 1
      ⟨1059, 1091, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_98 :
    b6rq_03_odBoxOk 1
      ⟨1091, 1123, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_99 :
    b6rq_03_odBoxOk 1
      ⟨1123, 1155, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_100 :
    b6rq_03_odBoxOk 1
      ⟨1155, 1187, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_101 :
    b6rq_03_odBoxOk 1
      ⟨1187, 1219, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_102 :
    b6rq_03_odBoxOk 1
      ⟨1219, 1251, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_103 :
    b6rq_03_odBoxOk 1
      ⟨1251, 1283, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_104 :
    b6rq_03_odBoxOk 1
      ⟨1283, 1315, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_105 :
    b6rq_03_odBoxOk 1
      ⟨1315, 1347, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_106 :
    b6rq_03_odBoxOk 1
      ⟨1347, 1411, 64, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_107 :
    b6rq_03_odBoxOk 1
      ⟨1411, 1475, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_108 :
    b6rq_03_odBoxOk 1
      ⟨1475, 1539, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_109 :
    b6rq_03_odBoxOk 1
      ⟨1539, 1603, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_110 :
    b6rq_03_odBoxOk 1
      ⟨1603, 1667, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_111 :
    b6rq_03_odBoxOk 1
      ⟨1667, 1731, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_112 :
    b6rq_03_odBoxOk 1
      ⟨1731, 1795, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_113 :
    b6rq_03_odBoxOk 1
      ⟨1795, 1859, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_114 :
    b6rq_03_odBoxOk 1
      ⟨1859, 1923, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_115 :
    b6rq_03_odBoxOk 1
      ⟨1923, 1987, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_116 :
    b6rq_03_odBoxOk 1
      ⟨1987, 2051, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_117 :
    b6rq_03_odBoxOk 1
      ⟨2051, 2115, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_118 :
    b6rq_03_odBoxOk 1
      ⟨2115, 2179, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_119 :
    b6rq_03_odBoxOk 1
      ⟨2179, 2243, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_120 :
    b6rq_03_odBoxOk 1
      ⟨2243, 2371, 64, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_121 :
    b6rq_03_odBoxOk 1
      ⟨2371, 2499, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_122 :
    b6rq_03_odBoxOk 1
      ⟨2499, 2627, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_123 :
    b6rq_03_odBoxOk 1
      ⟨2627, 2755, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_124 :
    b6rq_03_odBoxOk 1
      ⟨2755, 2883, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_125 :
    b6rq_03_odBoxOk 1
      ⟨5766, 5955, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_126 :
    b6rq_03_odBoxOk 1
      ⟨5955, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_03_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_03_pPos b6rq_03_pNeg b6rq_03_pPosCol b6rq_03_pNegCol
      10340 10347 27928 27932 20000 1
      48 1
      615 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_03_pPos b6rq_03_pNeg b6rq_03_pPosCol b6rq_03_pNegCol
      10340 10347 27928 27932 20000 1
      48 1
      2 1 (b6rq_03_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_59 <|
  hr
private theorem b6rq_03_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_03_pPos b6rq_03_pNeg b6rq_03_pPosCol b6rq_03_pNegCol
      10340 10347 27928 27932 20000 1
      48 1
      2243 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_03_pPos b6rq_03_pNeg b6rq_03_pPosCol b6rq_03_pNegCol
      10340 10347 27928 27932 20000 1
      48 1
      615 64 (b6rq_03_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_119 <|
  hr
private theorem b6rq_03_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_03_pPos b6rq_03_pNeg b6rq_03_pPosCol b6rq_03_pNegCol
      10340 10347 27928 27932 20000 1
      48 1
      2243 64 b6rq_03_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_03_od1_126 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rq_03_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_03_pPos b6rq_03_pNeg b6rq_03_pPosCol b6rq_03_pNegCol
      10340 10347 27928 27932 20000 1
      48 1
      2 1 b6rq_03_od1_boxes = true :=
  b6rq_03_od1_ok_s0 <|
  b6rq_03_od1_ok_s1 <|
  b6rq_03_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
