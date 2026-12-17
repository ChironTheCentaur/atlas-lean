/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A31baCore

/-!
# Mixed Odd Chunk 3 for `[0.516,0.517]x[1.2775,1.27875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m8a_31ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_31ba_od3_0 :
    m8a_31ba_odBoxOk 3
      ⟨128, 129, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_1 :
    m8a_31ba_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_2 :
    m8a_31ba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_3 :
    m8a_31ba_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_4 :
    m8a_31ba_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_5 :
    m8a_31ba_odBoxOk 3
      ⟨67, 68, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_6 :
    m8a_31ba_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_7 :
    m8a_31ba_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_8 :
    m8a_31ba_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_9 :
    m8a_31ba_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_10 :
    m8a_31ba_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_11 :
    m8a_31ba_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_12 :
    m8a_31ba_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_13 :
    m8a_31ba_odBoxOk 3
      ⟨143, 144, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_14 :
    m8a_31ba_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_15 :
    m8a_31ba_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_16 :
    m8a_31ba_odBoxOk 3
      ⟨290, 291, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_17 :
    m8a_31ba_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_18 :
    m8a_31ba_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_19 :
    m8a_31ba_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_20 :
    m8a_31ba_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_21 :
    m8a_31ba_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_22 :
    m8a_31ba_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_23 :
    m8a_31ba_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_24 :
    m8a_31ba_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_25 :
    m8a_31ba_odBoxOk 3
      ⟨590, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_26 :
    m8a_31ba_odBoxOk 3
      ⟨591, 593, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_27 :
    m8a_31ba_odBoxOk 3
      ⟨593, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_28 :
    m8a_31ba_odBoxOk 3
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_29 :
    m8a_31ba_odBoxOk 3
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_30 :
    m8a_31ba_odBoxOk 3
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_31 :
    m8a_31ba_odBoxOk 3
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_32 :
    m8a_31ba_odBoxOk 3
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_33 :
    m8a_31ba_odBoxOk 3
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_34 :
    m8a_31ba_odBoxOk 3
      ⟨607, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_35 :
    m8a_31ba_odBoxOk 3
      ⟨611, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_36 :
    m8a_31ba_odBoxOk 3
      ⟨615, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_37 :
    m8a_31ba_odBoxOk 3
      ⟨619, 623, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_38 :
    m8a_31ba_odBoxOk 3
      ⟨623, 627, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_39 :
    m8a_31ba_odBoxOk 3
      ⟨627, 631, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_40 :
    m8a_31ba_odBoxOk 3
      ⟨631, 635, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_41 :
    m8a_31ba_odBoxOk 3
      ⟨635, 639, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_42 :
    m8a_31ba_odBoxOk 3
      ⟨639, 647, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_43 :
    m8a_31ba_odBoxOk 3
      ⟨647, 655, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_44 :
    m8a_31ba_odBoxOk 3
      ⟨655, 663, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_45 :
    m8a_31ba_odBoxOk 3
      ⟨663, 671, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_46 :
    m8a_31ba_odBoxOk 3
      ⟨671, 679, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_47 :
    m8a_31ba_odBoxOk 3
      ⟨679, 687, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_48 :
    m8a_31ba_odBoxOk 3
      ⟨687, 695, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_49 :
    m8a_31ba_odBoxOk 3
      ⟨695, 703, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_50 :
    m8a_31ba_odBoxOk 3
      ⟨703, 711, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_51 :
    m8a_31ba_odBoxOk 3
      ⟨711, 719, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_52 :
    m8a_31ba_odBoxOk 3
      ⟨719, 727, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_53 :
    m8a_31ba_odBoxOk 3
      ⟨727, 735, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_54 :
    m8a_31ba_odBoxOk 3
      ⟨735, 743, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_55 :
    m8a_31ba_odBoxOk 3
      ⟨743, 759, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_56 :
    m8a_31ba_odBoxOk 3
      ⟨759, 775, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_57 :
    m8a_31ba_odBoxOk 3
      ⟨775, 791, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_58 :
    m8a_31ba_odBoxOk 3
      ⟨791, 807, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_59 :
    m8a_31ba_odBoxOk 3
      ⟨807, 823, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_60 :
    m8a_31ba_odBoxOk 3
      ⟨823, 839, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_61 :
    m8a_31ba_odBoxOk 3
      ⟨839, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_62 :
    m8a_31ba_odBoxOk 3
      ⟨855, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_63 :
    m8a_31ba_odBoxOk 3
      ⟨871, 887, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_64 :
    m8a_31ba_odBoxOk 3
      ⟨887, 903, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_65 :
    m8a_31ba_odBoxOk 3
      ⟨903, 919, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_66 :
    m8a_31ba_odBoxOk 3
      ⟨919, 935, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_67 :
    m8a_31ba_odBoxOk 3
      ⟨935, 951, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_68 :
    m8a_31ba_odBoxOk 3
      ⟨951, 967, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_69 :
    m8a_31ba_odBoxOk 3
      ⟨967, 983, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_70 :
    m8a_31ba_odBoxOk 3
      ⟨983, 999, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_71 :
    m8a_31ba_odBoxOk 3
      ⟨999, 1007, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_72 :
    m8a_31ba_odBoxOk 3
      ⟨1007, 1015, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_73 :
    m8a_31ba_odBoxOk 3
      ⟨1015, 1023, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_74 :
    m8a_31ba_odBoxOk 3
      ⟨1023, 1031, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_75 :
    m8a_31ba_odBoxOk 3
      ⟨1031, 1039, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_76 :
    m8a_31ba_odBoxOk 3
      ⟨1039, 1047, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_77 :
    m8a_31ba_odBoxOk 3
      ⟨1047, 1055, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_78 :
    m8a_31ba_odBoxOk 3
      ⟨1055, 1063, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_79 :
    m8a_31ba_odBoxOk 3
      ⟨1063, 1071, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_80 :
    m8a_31ba_odBoxOk 3
      ⟨1071, 1079, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_81 :
    m8a_31ba_odBoxOk 3
      ⟨1079, 1095, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_82 :
    m8a_31ba_odBoxOk 3
      ⟨1095, 1111, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_83 :
    m8a_31ba_odBoxOk 3
      ⟨1111, 1127, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_84 :
    m8a_31ba_odBoxOk 3
      ⟨1127, 1143, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_85 :
    m8a_31ba_odBoxOk 3
      ⟨1143, 1159, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_86 :
    m8a_31ba_odBoxOk 3
      ⟨1159, 1175, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_87 :
    m8a_31ba_odBoxOk 3
      ⟨1175, 1191, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_88 :
    m8a_31ba_odBoxOk 3
      ⟨1191, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_89 :
    m8a_31ba_odBoxOk 3
      ⟨1207, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_90 :
    m8a_31ba_odBoxOk 3
      ⟨1223, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_91 :
    m8a_31ba_odBoxOk 3
      ⟨1239, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_92 :
    m8a_31ba_odBoxOk 3
      ⟨1255, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_93 :
    m8a_31ba_odBoxOk 3
      ⟨1271, 1287, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_94 :
    m8a_31ba_odBoxOk 3
      ⟨1287, 1303, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_95 :
    m8a_31ba_odBoxOk 3
      ⟨1303, 1319, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_96 :
    m8a_31ba_odBoxOk 3
      ⟨1319, 1335, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_97 :
    m8a_31ba_odBoxOk 3
      ⟨1335, 1351, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_98 :
    m8a_31ba_odBoxOk 3
      ⟨1351, 1383, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_99 :
    m8a_31ba_odBoxOk 3
      ⟨1383, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_100 :
    m8a_31ba_odBoxOk 3
      ⟨1415, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_101 :
    m8a_31ba_odBoxOk 3
      ⟨1447, 1479, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_102 :
    m8a_31ba_odBoxOk 3
      ⟨1479, 1511, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_103 :
    m8a_31ba_odBoxOk 3
      ⟨1511, 1543, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_104 :
    m8a_31ba_odBoxOk 3
      ⟨1543, 1575, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_105 :
    m8a_31ba_odBoxOk 3
      ⟨1575, 1607, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_106 :
    m8a_31ba_odBoxOk 3
      ⟨1607, 1639, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_107 :
    m8a_31ba_odBoxOk 3
      ⟨1639, 1671, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_108 :
    m8a_31ba_odBoxOk 3
      ⟨1671, 1703, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_109 :
    m8a_31ba_odBoxOk 3
      ⟨1703, 1735, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_110 :
    m8a_31ba_odBoxOk 3
      ⟨1735, 1767, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_111 :
    m8a_31ba_odBoxOk 3
      ⟨1767, 1831, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_112 :
    m8a_31ba_odBoxOk 3
      ⟨1831, 1895, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_113 :
    m8a_31ba_odBoxOk 3
      ⟨1895, 1959, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_114 :
    m8a_31ba_odBoxOk 3
      ⟨1959, 2023, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_115 :
    m8a_31ba_odBoxOk 3
      ⟨2023, 2087, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_116 :
    m8a_31ba_odBoxOk 3
      ⟨2087, 2151, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_117 :
    m8a_31ba_odBoxOk 3
      ⟨2151, 2215, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_118 :
    m8a_31ba_odBoxOk 3
      ⟨2215, 2279, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_119 :
    m8a_31ba_odBoxOk 3
      ⟨2279, 2343, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_120 :
    m8a_31ba_odBoxOk 3
      ⟨2343, 2407, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_121 :
    m8a_31ba_odBoxOk 3
      ⟨2407, 2471, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_122 :
    m8a_31ba_odBoxOk 3
      ⟨2471, 2535, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_123 :
    m8a_31ba_odBoxOk 3
      ⟨2535, 2599, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_124 :
    m8a_31ba_odBoxOk 3
      ⟨2599, 2663, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_125 :
    m8a_31ba_odBoxOk 3
      ⟨2663, 2791, 128, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_126 :
    m8a_31ba_odBoxOk 3
      ⟨2791, 2919, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_127 :
    m8a_31ba_odBoxOk 3
      ⟨2919, 3047, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_128 :
    m8a_31ba_odBoxOk 3
      ⟨3047, 3175, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_129 :
    m8a_31ba_odBoxOk 3
      ⟨3175, 3303, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_130 :
    m8a_31ba_odBoxOk 3
      ⟨3303, 3431, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_131 :
    m8a_31ba_odBoxOk 3
      ⟨3431, 3559, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_132 :
    m8a_31ba_odBoxOk 3
      ⟨3559, 3687, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_133 :
    m8a_31ba_odBoxOk 3
      ⟨3687, 3815, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_134 :
    m8a_31ba_odBoxOk 3
      ⟨3815, 3943, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_135 :
    m8a_31ba_odBoxOk 3
      ⟨3943, 4071, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_136 :
    m8a_31ba_odBoxOk 3
      ⟨4071, 4199, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_137 :
    m8a_31ba_odBoxOk 3
      ⟨4199, 4327, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_138 :
    m8a_31ba_odBoxOk 3
      ⟨4327, 4455, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_139 :
    m8a_31ba_odBoxOk 3
      ⟨4455, 4711, 128, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_140 :
    m8a_31ba_odBoxOk 3
      ⟨4711, 4967, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_141 :
    m8a_31ba_odBoxOk 3
      ⟨4967, 5223, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_142 :
    m8a_31ba_odBoxOk 3
      ⟨5223, 5479, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_143 :
    m8a_31ba_odBoxOk 3
      ⟨5479, 5735, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_144 :
    m8a_31ba_odBoxOk 3
      ⟨11470, 11879, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_145 :
    m8a_31ba_odBoxOk 3
      ⟨11879, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31ba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_pPos m8a_31ba_pNeg m8a_31ba_pPosCol m8a_31ba_pNegCol
      2064 2068 5110 5115 4000 3
      48 1
      823 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_pPos m8a_31ba_pNeg m8a_31ba_pPosCol m8a_31ba_pNegCol
      2064 2068 5110 5115 4000 3
      48 1
      4 1 (m8a_31ba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_59 <|
  hr
private theorem m8a_31ba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_pPos m8a_31ba_pNeg m8a_31ba_pPosCol m8a_31ba_pNegCol
      2064 2068 5110 5115 4000 3
      48 1
      2343 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_pPos m8a_31ba_pNeg m8a_31ba_pPosCol m8a_31ba_pNegCol
      2064 2068 5110 5115 4000 3
      48 1
      823 128 (m8a_31ba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_119 <|
  hr
private theorem m8a_31ba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_pPos m8a_31ba_pNeg m8a_31ba_pPosCol m8a_31ba_pNegCol
      2064 2068 5110 5115 4000 3
      48 1
      2343 128 m8a_31ba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31ba_od3_145 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8a_31ba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31ba_pPos m8a_31ba_pNeg m8a_31ba_pPosCol m8a_31ba_pNegCol
      2064 2068 5110 5115 4000 3
      48 1
      4 1 m8a_31ba_od3_boxes = true :=
  m8a_31ba_od3_ok_s0 <|
  m8a_31ba_od3_ok_s1 <|
  m8a_31ba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
