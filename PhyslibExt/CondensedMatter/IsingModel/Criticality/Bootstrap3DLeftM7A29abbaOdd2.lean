/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A29abbaCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.514625]x[1.25625,1.2575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7a_29abba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_29abba_od2_0 :
    m7a_29abba_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_1 :
    m7a_29abba_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_2 :
    m7a_29abba_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_3 :
    m7a_29abba_odBoxOk 2
      ⟨51, 52, 16, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_4 :
    m7a_29abba_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_5 :
    m7a_29abba_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_6 :
    m7a_29abba_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_7 :
    m7a_29abba_odBoxOk 2
      ⟨107, 108, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_8 :
    m7a_29abba_odBoxOk 2
      ⟨216, 217, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_9 :
    m7a_29abba_odBoxOk 2
      ⟨217, 218, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_10 :
    m7a_29abba_odBoxOk 2
      ⟨218, 219, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_11 :
    m7a_29abba_odBoxOk 2
      ⟨219, 220, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_12 :
    m7a_29abba_odBoxOk 2
      ⟨220, 221, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_13 :
    m7a_29abba_odBoxOk 2
      ⟨221, 222, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_14 :
    m7a_29abba_odBoxOk 2
      ⟨222, 223, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_15 :
    m7a_29abba_odBoxOk 2
      ⟨223, 224, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_16 :
    m7a_29abba_odBoxOk 2
      ⟨448, 449, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_17 :
    m7a_29abba_odBoxOk 2
      ⟨449, 450, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_18 :
    m7a_29abba_odBoxOk 2
      ⟨450, 451, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_19 :
    m7a_29abba_odBoxOk 2
      ⟨451, 453, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_20 :
    m7a_29abba_odBoxOk 2
      ⟨453, 455, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_21 :
    m7a_29abba_odBoxOk 2
      ⟨455, 457, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_22 :
    m7a_29abba_odBoxOk 2
      ⟨457, 459, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_23 :
    m7a_29abba_odBoxOk 2
      ⟨459, 461, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_24 :
    m7a_29abba_odBoxOk 2
      ⟨461, 463, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_25 :
    m7a_29abba_odBoxOk 2
      ⟨463, 465, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_26 :
    m7a_29abba_odBoxOk 2
      ⟨465, 467, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_27 :
    m7a_29abba_odBoxOk 2
      ⟨467, 471, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_28 :
    m7a_29abba_odBoxOk 2
      ⟨471, 475, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_29 :
    m7a_29abba_odBoxOk 2
      ⟨475, 479, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_30 :
    m7a_29abba_odBoxOk 2
      ⟨479, 483, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_31 :
    m7a_29abba_odBoxOk 2
      ⟨483, 487, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_32 :
    m7a_29abba_odBoxOk 2
      ⟨487, 491, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_33 :
    m7a_29abba_odBoxOk 2
      ⟨491, 495, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_34 :
    m7a_29abba_odBoxOk 2
      ⟨495, 499, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_35 :
    m7a_29abba_odBoxOk 2
      ⟨499, 503, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_36 :
    m7a_29abba_odBoxOk 2
      ⟨503, 507, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_37 :
    m7a_29abba_odBoxOk 2
      ⟨507, 511, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_38 :
    m7a_29abba_odBoxOk 2
      ⟨511, 515, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_39 :
    m7a_29abba_odBoxOk 2
      ⟨515, 519, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_40 :
    m7a_29abba_odBoxOk 2
      ⟨519, 523, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_41 :
    m7a_29abba_odBoxOk 2
      ⟨523, 527, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_42 :
    m7a_29abba_odBoxOk 2
      ⟨527, 531, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_43 :
    m7a_29abba_odBoxOk 2
      ⟨531, 535, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_44 :
    m7a_29abba_odBoxOk 2
      ⟨535, 539, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_45 :
    m7a_29abba_odBoxOk 2
      ⟨539, 543, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_46 :
    m7a_29abba_odBoxOk 2
      ⟨543, 547, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_47 :
    m7a_29abba_odBoxOk 2
      ⟨547, 551, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_48 :
    m7a_29abba_odBoxOk 2
      ⟨551, 555, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_49 :
    m7a_29abba_odBoxOk 2
      ⟨555, 559, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_50 :
    m7a_29abba_odBoxOk 2
      ⟨559, 563, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_51 :
    m7a_29abba_odBoxOk 2
      ⟨563, 567, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_52 :
    m7a_29abba_odBoxOk 2
      ⟨567, 571, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_53 :
    m7a_29abba_odBoxOk 2
      ⟨571, 575, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_54 :
    m7a_29abba_odBoxOk 2
      ⟨575, 579, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_55 :
    m7a_29abba_odBoxOk 2
      ⟨579, 583, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_56 :
    m7a_29abba_odBoxOk 2
      ⟨583, 587, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_57 :
    m7a_29abba_odBoxOk 2
      ⟨587, 591, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_58 :
    m7a_29abba_odBoxOk 2
      ⟨591, 595, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_59 :
    m7a_29abba_odBoxOk 2
      ⟨595, 599, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_60 :
    m7a_29abba_odBoxOk 2
      ⟨599, 603, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_61 :
    m7a_29abba_odBoxOk 2
      ⟨603, 607, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_62 :
    m7a_29abba_odBoxOk 2
      ⟨607, 611, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_63 :
    m7a_29abba_odBoxOk 2
      ⟨611, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_64 :
    m7a_29abba_odBoxOk 2
      ⟨619, 627, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_65 :
    m7a_29abba_odBoxOk 2
      ⟨627, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_66 :
    m7a_29abba_odBoxOk 2
      ⟨635, 643, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_67 :
    m7a_29abba_odBoxOk 2
      ⟨643, 651, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_68 :
    m7a_29abba_odBoxOk 2
      ⟨651, 659, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_69 :
    m7a_29abba_odBoxOk 2
      ⟨659, 667, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_70 :
    m7a_29abba_odBoxOk 2
      ⟨667, 675, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_71 :
    m7a_29abba_odBoxOk 2
      ⟨675, 691, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_72 :
    m7a_29abba_odBoxOk 2
      ⟨691, 707, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_73 :
    m7a_29abba_odBoxOk 2
      ⟨707, 723, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_74 :
    m7a_29abba_odBoxOk 2
      ⟨723, 739, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_75 :
    m7a_29abba_odBoxOk 2
      ⟨739, 755, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_76 :
    m7a_29abba_odBoxOk 2
      ⟨755, 771, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_77 :
    m7a_29abba_odBoxOk 2
      ⟨771, 787, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_78 :
    m7a_29abba_odBoxOk 2
      ⟨787, 803, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_79 :
    m7a_29abba_odBoxOk 2
      ⟨803, 819, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_80 :
    m7a_29abba_odBoxOk 2
      ⟨819, 835, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_81 :
    m7a_29abba_odBoxOk 2
      ⟨835, 867, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_82 :
    m7a_29abba_odBoxOk 2
      ⟨867, 899, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_83 :
    m7a_29abba_odBoxOk 2
      ⟨899, 931, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_84 :
    m7a_29abba_odBoxOk 2
      ⟨931, 963, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_85 :
    m7a_29abba_odBoxOk 2
      ⟨963, 995, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_86 :
    m7a_29abba_odBoxOk 2
      ⟨995, 1027, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_87 :
    m7a_29abba_odBoxOk 2
      ⟨1027, 1059, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_88 :
    m7a_29abba_odBoxOk 2
      ⟨1059, 1091, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_89 :
    m7a_29abba_odBoxOk 2
      ⟨1091, 1123, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_90 :
    m7a_29abba_odBoxOk 2
      ⟨1123, 1155, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_91 :
    m7a_29abba_odBoxOk 2
      ⟨1155, 1187, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_92 :
    m7a_29abba_odBoxOk 2
      ⟨1187, 1219, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_93 :
    m7a_29abba_odBoxOk 2
      ⟨1219, 1251, 128, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_94 :
    m7a_29abba_odBoxOk 2
      ⟨1251, 1315, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_95 :
    m7a_29abba_odBoxOk 2
      ⟨1315, 1379, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_96 :
    m7a_29abba_odBoxOk 2
      ⟨1379, 1443, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_97 :
    m7a_29abba_odBoxOk 2
      ⟨1443, 1507, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_98 :
    m7a_29abba_odBoxOk 2
      ⟨1507, 1571, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_99 :
    m7a_29abba_odBoxOk 2
      ⟨1571, 1635, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_100 :
    m7a_29abba_odBoxOk 2
      ⟨1635, 1699, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_101 :
    m7a_29abba_odBoxOk 2
      ⟨1699, 1763, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_102 :
    m7a_29abba_odBoxOk 2
      ⟨1763, 1827, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_103 :
    m7a_29abba_odBoxOk 2
      ⟨1827, 1891, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_104 :
    m7a_29abba_odBoxOk 2
      ⟨1891, 1955, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_105 :
    m7a_29abba_odBoxOk 2
      ⟨1955, 2019, 128, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_106 :
    m7a_29abba_odBoxOk 2
      ⟨2019, 2083, 128, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_107 :
    m7a_29abba_odBoxOk 2
      ⟨2083, 2211, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_108 :
    m7a_29abba_odBoxOk 2
      ⟨2211, 2339, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_109 :
    m7a_29abba_odBoxOk 2
      ⟨2339, 2467, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_110 :
    m7a_29abba_odBoxOk 2
      ⟨2467, 2595, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_111 :
    m7a_29abba_odBoxOk 2
      ⟨2595, 2723, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_112 :
    m7a_29abba_odBoxOk 2
      ⟨2723, 2851, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_113 :
    m7a_29abba_odBoxOk 2
      ⟨2851, 2979, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_114 :
    m7a_29abba_odBoxOk 2
      ⟨2979, 3107, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_115 :
    m7a_29abba_odBoxOk 2
      ⟨3107, 3235, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_116 :
    m7a_29abba_odBoxOk 2
      ⟨3235, 3363, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_117 :
    m7a_29abba_odBoxOk 2
      ⟨3363, 3491, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_118 :
    m7a_29abba_odBoxOk 2
      ⟨3491, 3747, 128, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_119 :
    m7a_29abba_odBoxOk 2
      ⟨3747, 4003, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_120 :
    m7a_29abba_odBoxOk 2
      ⟨4003, 4259, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_121 :
    m7a_29abba_odBoxOk 2
      ⟨4259, 4515, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_122 :
    m7a_29abba_odBoxOk 2
      ⟨4515, 4771, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_123 :
    m7a_29abba_odBoxOk 2
      ⟨4771, 5027, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_124 :
    m7a_29abba_odBoxOk 2
      ⟨5027, 5283, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_125 :
    m7a_29abba_odBoxOk 2
      ⟨5283, 5539, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_126 :
    m7a_29abba_odBoxOk 2
      ⟨5539, 5795, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_127 :
    m7a_29abba_odBoxOk 2
      ⟨5795, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abba_pPos m7a_29abba_pNeg m7a_29abba_pPosCol m7a_29abba_pNegCol
      4114 4117 10050 10060 8000 2
      48 1
      599 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abba_pPos m7a_29abba_pNeg m7a_29abba_pPosCol m7a_29abba_pNegCol
      4114 4117 10050 10060 8000 2
      48 1
      3 1 (m7a_29abba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_59 <|
  hr
private theorem m7a_29abba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abba_pPos m7a_29abba_pNeg m7a_29abba_pPosCol m7a_29abba_pNegCol
      4114 4117 10050 10060 8000 2
      48 1
      4003 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abba_pPos m7a_29abba_pNeg m7a_29abba_pPosCol m7a_29abba_pNegCol
      4114 4117 10050 10060 8000 2
      48 1
      599 128 (m7a_29abba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_119 <|
  hr
private theorem m7a_29abba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abba_pPos m7a_29abba_pNeg m7a_29abba_pPosCol m7a_29abba_pNegCol
      4114 4117 10050 10060 8000 2
      48 1
      4003 128 m7a_29abba_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od2_127 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_29abba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abba_pPos m7a_29abba_pNeg m7a_29abba_pPosCol m7a_29abba_pNegCol
      4114 4117 10050 10060 8000 2
      48 1
      3 1 m7a_29abba_od2_boxes = true :=
  m7a_29abba_od2_ok_s0 <|
  m7a_29abba_od2_ok_s1 <|
  m7a_29abba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
