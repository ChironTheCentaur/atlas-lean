/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A35babCore

/-!
# Mixed Odd Chunk 2 for `[0.5135,0.51425]x[1.28875,1.29]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7a_35bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_35bab_od2_0 :
    m7a_35bab_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_1 :
    m7a_35bab_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_2 :
    m7a_35bab_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_3 :
    m7a_35bab_odBoxOk 2
      ⟨51, 52, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_4 :
    m7a_35bab_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_5 :
    m7a_35bab_odBoxOk 2
      ⟨105, 106, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_6 :
    m7a_35bab_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_7 :
    m7a_35bab_odBoxOk 2
      ⟨107, 108, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_8 :
    m7a_35bab_odBoxOk 2
      ⟨108, 109, 32, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_9 :
    m7a_35bab_odBoxOk 2
      ⟨218, 219, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_10 :
    m7a_35bab_odBoxOk 2
      ⟨219, 220, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_11 :
    m7a_35bab_odBoxOk 2
      ⟨220, 221, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_12 :
    m7a_35bab_odBoxOk 2
      ⟨221, 222, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_13 :
    m7a_35bab_odBoxOk 2
      ⟨222, 223, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_14 :
    m7a_35bab_odBoxOk 2
      ⟨223, 224, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_15 :
    m7a_35bab_odBoxOk 2
      ⟨448, 449, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_16 :
    m7a_35bab_odBoxOk 2
      ⟨449, 451, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_17 :
    m7a_35bab_odBoxOk 2
      ⟨451, 453, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_18 :
    m7a_35bab_odBoxOk 2
      ⟨453, 455, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_19 :
    m7a_35bab_odBoxOk 2
      ⟨455, 457, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_20 :
    m7a_35bab_odBoxOk 2
      ⟨457, 459, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_21 :
    m7a_35bab_odBoxOk 2
      ⟨459, 461, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_22 :
    m7a_35bab_odBoxOk 2
      ⟨461, 463, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_23 :
    m7a_35bab_odBoxOk 2
      ⟨463, 465, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_24 :
    m7a_35bab_odBoxOk 2
      ⟨465, 467, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_25 :
    m7a_35bab_odBoxOk 2
      ⟨467, 471, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_26 :
    m7a_35bab_odBoxOk 2
      ⟨471, 475, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_27 :
    m7a_35bab_odBoxOk 2
      ⟨475, 479, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_28 :
    m7a_35bab_odBoxOk 2
      ⟨479, 483, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_29 :
    m7a_35bab_odBoxOk 2
      ⟨483, 487, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_30 :
    m7a_35bab_odBoxOk 2
      ⟨487, 491, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_31 :
    m7a_35bab_odBoxOk 2
      ⟨491, 495, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_32 :
    m7a_35bab_odBoxOk 2
      ⟨495, 499, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_33 :
    m7a_35bab_odBoxOk 2
      ⟨499, 503, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_34 :
    m7a_35bab_odBoxOk 2
      ⟨503, 507, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_35 :
    m7a_35bab_odBoxOk 2
      ⟨507, 511, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_36 :
    m7a_35bab_odBoxOk 2
      ⟨511, 515, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_37 :
    m7a_35bab_odBoxOk 2
      ⟨515, 519, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_38 :
    m7a_35bab_odBoxOk 2
      ⟨519, 523, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_39 :
    m7a_35bab_odBoxOk 2
      ⟨523, 527, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_40 :
    m7a_35bab_odBoxOk 2
      ⟨527, 531, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_41 :
    m7a_35bab_odBoxOk 2
      ⟨531, 535, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_42 :
    m7a_35bab_odBoxOk 2
      ⟨535, 539, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_43 :
    m7a_35bab_odBoxOk 2
      ⟨539, 543, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_44 :
    m7a_35bab_odBoxOk 2
      ⟨543, 547, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_45 :
    m7a_35bab_odBoxOk 2
      ⟨547, 551, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_46 :
    m7a_35bab_odBoxOk 2
      ⟨551, 555, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_47 :
    m7a_35bab_odBoxOk 2
      ⟨555, 559, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_48 :
    m7a_35bab_odBoxOk 2
      ⟨559, 563, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_49 :
    m7a_35bab_odBoxOk 2
      ⟨563, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_50 :
    m7a_35bab_odBoxOk 2
      ⟨567, 571, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_51 :
    m7a_35bab_odBoxOk 2
      ⟨571, 573, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_52 :
    m7a_35bab_odBoxOk 2
      ⟨573, 575, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_53 :
    m7a_35bab_odBoxOk 2
      ⟨575, 577, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_54 :
    m7a_35bab_odBoxOk 2
      ⟨577, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_55 :
    m7a_35bab_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_56 :
    m7a_35bab_odBoxOk 2
      ⟨581, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_57 :
    m7a_35bab_odBoxOk 2
      ⟨583, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_58 :
    m7a_35bab_odBoxOk 2
      ⟨585, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_59 :
    m7a_35bab_odBoxOk 2
      ⟨587, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_60 :
    m7a_35bab_odBoxOk 2
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_61 :
    m7a_35bab_odBoxOk 2
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_62 :
    m7a_35bab_odBoxOk 2
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_63 :
    m7a_35bab_odBoxOk 2
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_64 :
    m7a_35bab_odBoxOk 2
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_65 :
    m7a_35bab_odBoxOk 2
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_66 :
    m7a_35bab_odBoxOk 2
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_67 :
    m7a_35bab_odBoxOk 2
      ⟨603, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_68 :
    m7a_35bab_odBoxOk 2
      ⟨607, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_69 :
    m7a_35bab_odBoxOk 2
      ⟨611, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_70 :
    m7a_35bab_odBoxOk 2
      ⟨615, 619, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_71 :
    m7a_35bab_odBoxOk 2
      ⟨619, 623, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_72 :
    m7a_35bab_odBoxOk 2
      ⟨623, 627, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_73 :
    m7a_35bab_odBoxOk 2
      ⟨627, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_74 :
    m7a_35bab_odBoxOk 2
      ⟨631, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_75 :
    m7a_35bab_odBoxOk 2
      ⟨639, 647, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_76 :
    m7a_35bab_odBoxOk 2
      ⟨647, 655, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_77 :
    m7a_35bab_odBoxOk 2
      ⟨655, 663, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_78 :
    m7a_35bab_odBoxOk 2
      ⟨663, 671, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_79 :
    m7a_35bab_odBoxOk 2
      ⟨671, 679, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_80 :
    m7a_35bab_odBoxOk 2
      ⟨679, 687, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_81 :
    m7a_35bab_odBoxOk 2
      ⟨687, 695, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_82 :
    m7a_35bab_odBoxOk 2
      ⟨695, 711, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_83 :
    m7a_35bab_odBoxOk 2
      ⟨711, 727, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_84 :
    m7a_35bab_odBoxOk 2
      ⟨727, 743, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_85 :
    m7a_35bab_odBoxOk 2
      ⟨743, 759, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_86 :
    m7a_35bab_odBoxOk 2
      ⟨759, 775, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_87 :
    m7a_35bab_odBoxOk 2
      ⟨775, 791, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_88 :
    m7a_35bab_odBoxOk 2
      ⟨791, 807, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_89 :
    m7a_35bab_odBoxOk 2
      ⟨807, 823, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_90 :
    m7a_35bab_odBoxOk 2
      ⟨823, 839, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_91 :
    m7a_35bab_odBoxOk 2
      ⟨839, 871, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_92 :
    m7a_35bab_odBoxOk 2
      ⟨871, 903, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_93 :
    m7a_35bab_odBoxOk 2
      ⟨903, 935, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_94 :
    m7a_35bab_odBoxOk 2
      ⟨935, 967, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_95 :
    m7a_35bab_odBoxOk 2
      ⟨967, 999, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_96 :
    m7a_35bab_odBoxOk 2
      ⟨999, 1031, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_97 :
    m7a_35bab_odBoxOk 2
      ⟨1031, 1063, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_98 :
    m7a_35bab_odBoxOk 2
      ⟨1063, 1095, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_99 :
    m7a_35bab_odBoxOk 2
      ⟨1095, 1127, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_100 :
    m7a_35bab_odBoxOk 2
      ⟨1127, 1159, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_101 :
    m7a_35bab_odBoxOk 2
      ⟨1159, 1191, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_102 :
    m7a_35bab_odBoxOk 2
      ⟨1191, 1223, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_103 :
    m7a_35bab_odBoxOk 2
      ⟨1223, 1255, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_104 :
    m7a_35bab_odBoxOk 2
      ⟨1255, 1287, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_105 :
    m7a_35bab_odBoxOk 2
      ⟨1287, 1351, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_106 :
    m7a_35bab_odBoxOk 2
      ⟨1351, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_107 :
    m7a_35bab_odBoxOk 2
      ⟨1415, 1479, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_108 :
    m7a_35bab_odBoxOk 2
      ⟨1479, 1543, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_109 :
    m7a_35bab_odBoxOk 2
      ⟨1543, 1607, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_110 :
    m7a_35bab_odBoxOk 2
      ⟨1607, 1671, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_111 :
    m7a_35bab_odBoxOk 2
      ⟨1671, 1735, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_112 :
    m7a_35bab_odBoxOk 2
      ⟨1735, 1799, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_113 :
    m7a_35bab_odBoxOk 2
      ⟨1799, 1863, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_114 :
    m7a_35bab_odBoxOk 2
      ⟨1863, 1927, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_115 :
    m7a_35bab_odBoxOk 2
      ⟨1927, 1991, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_116 :
    m7a_35bab_odBoxOk 2
      ⟨1991, 2055, 128, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_117 :
    m7a_35bab_odBoxOk 2
      ⟨2055, 2119, 128, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_118 :
    m7a_35bab_odBoxOk 2
      ⟨2119, 2247, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_119 :
    m7a_35bab_odBoxOk 2
      ⟨2247, 2375, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_120 :
    m7a_35bab_odBoxOk 2
      ⟨2375, 2503, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_121 :
    m7a_35bab_odBoxOk 2
      ⟨2503, 2631, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_122 :
    m7a_35bab_odBoxOk 2
      ⟨2631, 2759, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_123 :
    m7a_35bab_odBoxOk 2
      ⟨2759, 2887, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_124 :
    m7a_35bab_odBoxOk 2
      ⟨2887, 3015, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_125 :
    m7a_35bab_odBoxOk 2
      ⟨3015, 3143, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_126 :
    m7a_35bab_odBoxOk 2
      ⟨3143, 3271, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_127 :
    m7a_35bab_odBoxOk 2
      ⟨3271, 3399, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_128 :
    m7a_35bab_odBoxOk 2
      ⟨3399, 3527, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_129 :
    m7a_35bab_odBoxOk 2
      ⟨3527, 3783, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_130 :
    m7a_35bab_odBoxOk 2
      ⟨3783, 4039, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_131 :
    m7a_35bab_odBoxOk 2
      ⟨4039, 4295, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_132 :
    m7a_35bab_odBoxOk 2
      ⟨4295, 4551, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_133 :
    m7a_35bab_odBoxOk 2
      ⟨4551, 4807, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_134 :
    m7a_35bab_odBoxOk 2
      ⟨4807, 5063, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_135 :
    m7a_35bab_odBoxOk 2
      ⟨5063, 5319, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_136 :
    m7a_35bab_odBoxOk 2
      ⟨5319, 5575, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_137 :
    m7a_35bab_odBoxOk 2
      ⟨5575, 5831, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_138 :
    m7a_35bab_odBoxOk 2
      ⟨5831, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bab_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bab_pPos m7a_35bab_pNeg m7a_35bab_pPosCol m7a_35bab_pNegCol
      2054 2057 5155 5160 4000 2
      48 1
      589 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bab_pPos m7a_35bab_pNeg m7a_35bab_pPosCol m7a_35bab_pNegCol
      2054 2057 5155 5160 4000 2
      48 1
      3 1 (m7a_35bab_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_59 <|
  hr
private theorem m7a_35bab_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bab_pPos m7a_35bab_pNeg m7a_35bab_pPosCol m7a_35bab_pNegCol
      2054 2057 5155 5160 4000 2
      48 1
      2375 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bab_pPos m7a_35bab_pNeg m7a_35bab_pPosCol m7a_35bab_pNegCol
      2054 2057 5155 5160 4000 2
      48 1
      589 128 (m7a_35bab_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_119 <|
  hr
private theorem m7a_35bab_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bab_pPos m7a_35bab_pNeg m7a_35bab_pPosCol m7a_35bab_pNegCol
      2054 2057 5155 5160 4000 2
      48 1
      2375 128 m7a_35bab_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bab_od2_138 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_35bab_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bab_pPos m7a_35bab_pNeg m7a_35bab_pPosCol m7a_35bab_pNegCol
      2054 2057 5155 5160 4000 2
      48 1
      3 1 m7a_35bab_od2_boxes = true :=
  m7a_35bab_od2_ok_s0 <|
  m7a_35bab_od2_ok_s1 <|
  m7a_35bab_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
