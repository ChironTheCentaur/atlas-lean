/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A17aCore

/-!
# Mixed Odd Chunk 2 for `[0.512,0.5135]x[1.285,1.2875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7a_17a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_17a_od2_0 :
    m7a_17a_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_1 :
    m7a_17a_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_2 :
    m7a_17a_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_3 :
    m7a_17a_odBoxOk 2
      ⟨51, 52, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_4 :
    m7a_17a_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_5 :
    m7a_17a_odBoxOk 2
      ⟨105, 106, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_6 :
    m7a_17a_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_7 :
    m7a_17a_odBoxOk 2
      ⟨107, 108, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_8 :
    m7a_17a_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_9 :
    m7a_17a_odBoxOk 2
      ⟨217, 218, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_10 :
    m7a_17a_odBoxOk 2
      ⟨218, 219, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_11 :
    m7a_17a_odBoxOk 2
      ⟨219, 220, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_12 :
    m7a_17a_odBoxOk 2
      ⟨220, 221, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_13 :
    m7a_17a_odBoxOk 2
      ⟨221, 222, 64, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_14 :
    m7a_17a_odBoxOk 2
      ⟨222, 223, 64, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_15 :
    m7a_17a_odBoxOk 2
      ⟨223, 224, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_16 :
    m7a_17a_odBoxOk 2
      ⟨448, 449, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_17 :
    m7a_17a_odBoxOk 2
      ⟨449, 450, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_18 :
    m7a_17a_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_19 :
    m7a_17a_odBoxOk 2
      ⟨451, 453, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_20 :
    m7a_17a_odBoxOk 2
      ⟨453, 455, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_21 :
    m7a_17a_odBoxOk 2
      ⟨455, 457, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_22 :
    m7a_17a_odBoxOk 2
      ⟨457, 459, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_23 :
    m7a_17a_odBoxOk 2
      ⟨459, 461, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_24 :
    m7a_17a_odBoxOk 2
      ⟨461, 463, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_25 :
    m7a_17a_odBoxOk 2
      ⟨463, 465, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_26 :
    m7a_17a_odBoxOk 2
      ⟨465, 467, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_27 :
    m7a_17a_odBoxOk 2
      ⟨467, 469, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_28 :
    m7a_17a_odBoxOk 2
      ⟨469, 473, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_29 :
    m7a_17a_odBoxOk 2
      ⟨473, 477, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_30 :
    m7a_17a_odBoxOk 2
      ⟨477, 481, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_31 :
    m7a_17a_odBoxOk 2
      ⟨481, 485, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_32 :
    m7a_17a_odBoxOk 2
      ⟨485, 489, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_33 :
    m7a_17a_odBoxOk 2
      ⟨489, 493, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_34 :
    m7a_17a_odBoxOk 2
      ⟨493, 497, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_35 :
    m7a_17a_odBoxOk 2
      ⟨497, 501, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_36 :
    m7a_17a_odBoxOk 2
      ⟨501, 505, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_37 :
    m7a_17a_odBoxOk 2
      ⟨505, 509, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_38 :
    m7a_17a_odBoxOk 2
      ⟨509, 513, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_39 :
    m7a_17a_odBoxOk 2
      ⟨513, 517, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_40 :
    m7a_17a_odBoxOk 2
      ⟨517, 521, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_41 :
    m7a_17a_odBoxOk 2
      ⟨521, 525, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_42 :
    m7a_17a_odBoxOk 2
      ⟨525, 529, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_43 :
    m7a_17a_odBoxOk 2
      ⟨529, 533, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_44 :
    m7a_17a_odBoxOk 2
      ⟨533, 537, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_45 :
    m7a_17a_odBoxOk 2
      ⟨537, 541, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_46 :
    m7a_17a_odBoxOk 2
      ⟨541, 545, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_47 :
    m7a_17a_odBoxOk 2
      ⟨545, 549, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_48 :
    m7a_17a_odBoxOk 2
      ⟨549, 553, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_49 :
    m7a_17a_odBoxOk 2
      ⟨553, 557, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_50 :
    m7a_17a_odBoxOk 2
      ⟨557, 561, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_51 :
    m7a_17a_odBoxOk 2
      ⟨561, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_52 :
    m7a_17a_odBoxOk 2
      ⟨565, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_53 :
    m7a_17a_odBoxOk 2
      ⟨569, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_54 :
    m7a_17a_odBoxOk 2
      ⟨573, 575, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_55 :
    m7a_17a_odBoxOk 2
      ⟨575, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_56 :
    m7a_17a_odBoxOk 2
      ⟨577, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_57 :
    m7a_17a_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_58 :
    m7a_17a_odBoxOk 2
      ⟨581, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_59 :
    m7a_17a_odBoxOk 2
      ⟨583, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_60 :
    m7a_17a_odBoxOk 2
      ⟨585, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_61 :
    m7a_17a_odBoxOk 2
      ⟨587, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_62 :
    m7a_17a_odBoxOk 2
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_63 :
    m7a_17a_odBoxOk 2
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_64 :
    m7a_17a_odBoxOk 2
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_65 :
    m7a_17a_odBoxOk 2
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_66 :
    m7a_17a_odBoxOk 2
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_67 :
    m7a_17a_odBoxOk 2
      ⟨599, 603, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_68 :
    m7a_17a_odBoxOk 2
      ⟨603, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_69 :
    m7a_17a_odBoxOk 2
      ⟨607, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_70 :
    m7a_17a_odBoxOk 2
      ⟨611, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_71 :
    m7a_17a_odBoxOk 2
      ⟨615, 619, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_72 :
    m7a_17a_odBoxOk 2
      ⟨619, 623, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_73 :
    m7a_17a_odBoxOk 2
      ⟨623, 627, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_74 :
    m7a_17a_odBoxOk 2
      ⟨627, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_75 :
    m7a_17a_odBoxOk 2
      ⟨635, 643, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_76 :
    m7a_17a_odBoxOk 2
      ⟨643, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_77 :
    m7a_17a_odBoxOk 2
      ⟨651, 659, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_78 :
    m7a_17a_odBoxOk 2
      ⟨659, 667, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_79 :
    m7a_17a_odBoxOk 2
      ⟨667, 675, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_80 :
    m7a_17a_odBoxOk 2
      ⟨675, 683, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_81 :
    m7a_17a_odBoxOk 2
      ⟨683, 691, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_82 :
    m7a_17a_odBoxOk 2
      ⟨691, 707, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_83 :
    m7a_17a_odBoxOk 2
      ⟨707, 723, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_84 :
    m7a_17a_odBoxOk 2
      ⟨723, 739, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_85 :
    m7a_17a_odBoxOk 2
      ⟨739, 755, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_86 :
    m7a_17a_odBoxOk 2
      ⟨755, 771, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_87 :
    m7a_17a_odBoxOk 2
      ⟨771, 787, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_88 :
    m7a_17a_odBoxOk 2
      ⟨787, 803, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_89 :
    m7a_17a_odBoxOk 2
      ⟨803, 819, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_90 :
    m7a_17a_odBoxOk 2
      ⟨819, 835, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_91 :
    m7a_17a_odBoxOk 2
      ⟨835, 867, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_92 :
    m7a_17a_odBoxOk 2
      ⟨867, 899, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_93 :
    m7a_17a_odBoxOk 2
      ⟨899, 931, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_94 :
    m7a_17a_odBoxOk 2
      ⟨931, 963, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_95 :
    m7a_17a_odBoxOk 2
      ⟨963, 995, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_96 :
    m7a_17a_odBoxOk 2
      ⟨995, 1027, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_97 :
    m7a_17a_odBoxOk 2
      ⟨1027, 1059, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_98 :
    m7a_17a_odBoxOk 2
      ⟨1059, 1091, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_99 :
    m7a_17a_odBoxOk 2
      ⟨1091, 1123, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_100 :
    m7a_17a_odBoxOk 2
      ⟨1123, 1155, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_101 :
    m7a_17a_odBoxOk 2
      ⟨1155, 1187, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_102 :
    m7a_17a_odBoxOk 2
      ⟨1187, 1219, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_103 :
    m7a_17a_odBoxOk 2
      ⟨1219, 1251, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_104 :
    m7a_17a_odBoxOk 2
      ⟨1251, 1283, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_105 :
    m7a_17a_odBoxOk 2
      ⟨1283, 1347, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_106 :
    m7a_17a_odBoxOk 2
      ⟨1347, 1411, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_107 :
    m7a_17a_odBoxOk 2
      ⟨1411, 1475, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_108 :
    m7a_17a_odBoxOk 2
      ⟨1475, 1539, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_109 :
    m7a_17a_odBoxOk 2
      ⟨1539, 1603, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_110 :
    m7a_17a_odBoxOk 2
      ⟨1603, 1667, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_111 :
    m7a_17a_odBoxOk 2
      ⟨1667, 1731, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_112 :
    m7a_17a_odBoxOk 2
      ⟨1731, 1795, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_113 :
    m7a_17a_odBoxOk 2
      ⟨1795, 1859, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_114 :
    m7a_17a_odBoxOk 2
      ⟨1859, 1923, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_115 :
    m7a_17a_odBoxOk 2
      ⟨1923, 1987, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_116 :
    m7a_17a_odBoxOk 2
      ⟨1987, 2051, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_117 :
    m7a_17a_odBoxOk 2
      ⟨2051, 2115, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_118 :
    m7a_17a_odBoxOk 2
      ⟨2115, 2243, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_119 :
    m7a_17a_odBoxOk 2
      ⟨2243, 2371, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_120 :
    m7a_17a_odBoxOk 2
      ⟨2371, 2499, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_121 :
    m7a_17a_odBoxOk 2
      ⟨2499, 2627, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_122 :
    m7a_17a_odBoxOk 2
      ⟨2627, 2755, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_123 :
    m7a_17a_odBoxOk 2
      ⟨2755, 2883, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_124 :
    m7a_17a_odBoxOk 2
      ⟨2883, 3011, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_125 :
    m7a_17a_odBoxOk 2
      ⟨3011, 3139, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_126 :
    m7a_17a_odBoxOk 2
      ⟨3139, 3267, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_127 :
    m7a_17a_odBoxOk 2
      ⟨3267, 3395, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_128 :
    m7a_17a_odBoxOk 2
      ⟨3395, 3523, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_129 :
    m7a_17a_odBoxOk 2
      ⟨3523, 3779, 128, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_130 :
    m7a_17a_odBoxOk 2
      ⟨3779, 4035, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_131 :
    m7a_17a_odBoxOk 2
      ⟨4035, 4291, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_132 :
    m7a_17a_odBoxOk 2
      ⟨4291, 4547, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_133 :
    m7a_17a_odBoxOk 2
      ⟨4547, 4803, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_134 :
    m7a_17a_odBoxOk 2
      ⟨4803, 5059, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_135 :
    m7a_17a_odBoxOk 2
      ⟨5059, 5315, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_136 :
    m7a_17a_odBoxOk 2
      ⟨5315, 5571, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_137 :
    m7a_17a_odBoxOk 2
      ⟨5571, 5827, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_138 :
    m7a_17a_odBoxOk 2
      ⟨5827, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_17a_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17a_pPos m7a_17a_pNeg m7a_17a_pPosCol m7a_17a_pNegCol
      1024 1027 2570 2575 2000 2
      48 1
      585 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17a_pPos m7a_17a_pNeg m7a_17a_pPosCol m7a_17a_pNegCol
      1024 1027 2570 2575 2000 2
      48 1
      3 1 (m7a_17a_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_59 <|
  hr
private theorem m7a_17a_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17a_pPos m7a_17a_pNeg m7a_17a_pPosCol m7a_17a_pNegCol
      1024 1027 2570 2575 2000 2
      48 1
      2371 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17a_pPos m7a_17a_pNeg m7a_17a_pPosCol m7a_17a_pNegCol
      1024 1027 2570 2575 2000 2
      48 1
      585 128 (m7a_17a_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_119 <|
  hr
private theorem m7a_17a_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17a_pPos m7a_17a_pNeg m7a_17a_pPosCol m7a_17a_pNegCol
      1024 1027 2570 2575 2000 2
      48 1
      2371 128 m7a_17a_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_17a_od2_138 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_17a_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_17a_pPos m7a_17a_pNeg m7a_17a_pPosCol m7a_17a_pNegCol
      1024 1027 2570 2575 2000 2
      48 1
      3 1 m7a_17a_od2_boxes = true :=
  m7a_17a_od2_ok_s0 <|
  m7a_17a_od2_ok_s1 <|
  m7a_17a_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
