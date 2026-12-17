/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B13aCore

/-!
# Mixed Odd Chunk 8 for `[0.515,0.516]x[1.345,1.3475]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m8b_13a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_13a_od8_0 :
    m8b_13a_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_1 :
    m8b_13a_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_2 :
    m8b_13a_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_3 :
    m8b_13a_odBoxOk 8
      ⟨75, 76, 8, 39, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_4 :
    m8b_13a_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_5 :
    m8b_13a_odBoxOk 8
      ⟨153, 154, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_6 :
    m8b_13a_odBoxOk 8
      ⟨154, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_7 :
    m8b_13a_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_8 :
    m8b_13a_odBoxOk 8
      ⟨156, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_9 :
    m8b_13a_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_10 :
    m8b_13a_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_11 :
    m8b_13a_odBoxOk 8
      ⟨318, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_12 :
    m8b_13a_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_13 :
    m8b_13a_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_14 :
    m8b_13a_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_15 :
    m8b_13a_odBoxOk 8
      ⟨322, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_16 :
    m8b_13a_odBoxOk 8
      ⟨323, 324, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_17 :
    m8b_13a_odBoxOk 8
      ⟨324, 325, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_18 :
    m8b_13a_odBoxOk 8
      ⟨650, 651, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_19 :
    m8b_13a_odBoxOk 8
      ⟨651, 652, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_20 :
    m8b_13a_odBoxOk 8
      ⟨652, 653, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_21 :
    m8b_13a_odBoxOk 8
      ⟨653, 654, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_22 :
    m8b_13a_odBoxOk 8
      ⟨654, 655, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_23 :
    m8b_13a_odBoxOk 8
      ⟨655, 657, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_24 :
    m8b_13a_odBoxOk 8
      ⟨657, 659, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_25 :
    m8b_13a_odBoxOk 8
      ⟨659, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_26 :
    m8b_13a_odBoxOk 8
      ⟨661, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_27 :
    m8b_13a_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_28 :
    m8b_13a_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_29 :
    m8b_13a_odBoxOk 8
      ⟨667, 669, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_30 :
    m8b_13a_odBoxOk 8
      ⟨669, 671, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_31 :
    m8b_13a_odBoxOk 8
      ⟨671, 675, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_32 :
    m8b_13a_odBoxOk 8
      ⟨675, 679, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_33 :
    m8b_13a_odBoxOk 8
      ⟨679, 683, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_34 :
    m8b_13a_odBoxOk 8
      ⟨683, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_35 :
    m8b_13a_odBoxOk 8
      ⟨687, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_36 :
    m8b_13a_odBoxOk 8
      ⟨691, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_37 :
    m8b_13a_odBoxOk 8
      ⟨695, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_38 :
    m8b_13a_odBoxOk 8
      ⟨699, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_39 :
    m8b_13a_odBoxOk 8
      ⟨703, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_40 :
    m8b_13a_odBoxOk 8
      ⟨707, 711, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_41 :
    m8b_13a_odBoxOk 8
      ⟨711, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_42 :
    m8b_13a_odBoxOk 8
      ⟨715, 723, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_43 :
    m8b_13a_odBoxOk 8
      ⟨723, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_44 :
    m8b_13a_odBoxOk 8
      ⟨731, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_45 :
    m8b_13a_odBoxOk 8
      ⟨739, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_46 :
    m8b_13a_odBoxOk 8
      ⟨747, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_47 :
    m8b_13a_odBoxOk 8
      ⟨755, 763, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_48 :
    m8b_13a_odBoxOk 8
      ⟨763, 771, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_49 :
    m8b_13a_odBoxOk 8
      ⟨771, 779, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_50 :
    m8b_13a_odBoxOk 8
      ⟨779, 787, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_51 :
    m8b_13a_odBoxOk 8
      ⟨787, 795, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_52 :
    m8b_13a_odBoxOk 8
      ⟨795, 803, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_53 :
    m8b_13a_odBoxOk 8
      ⟨803, 811, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_54 :
    m8b_13a_odBoxOk 8
      ⟨811, 819, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_55 :
    m8b_13a_odBoxOk 8
      ⟨819, 827, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_56 :
    m8b_13a_odBoxOk 8
      ⟨827, 835, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_57 :
    m8b_13a_odBoxOk 8
      ⟨835, 843, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_58 :
    m8b_13a_odBoxOk 8
      ⟨843, 851, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_59 :
    m8b_13a_odBoxOk 8
      ⟨851, 859, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_60 :
    m8b_13a_odBoxOk 8
      ⟨859, 867, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_61 :
    m8b_13a_odBoxOk 8
      ⟨867, 875, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_62 :
    m8b_13a_odBoxOk 8
      ⟨875, 883, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_63 :
    m8b_13a_odBoxOk 8
      ⟨883, 899, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_64 :
    m8b_13a_odBoxOk 8
      ⟨899, 915, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_65 :
    m8b_13a_odBoxOk 8
      ⟨915, 931, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_66 :
    m8b_13a_odBoxOk 8
      ⟨931, 947, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_67 :
    m8b_13a_odBoxOk 8
      ⟨947, 963, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_68 :
    m8b_13a_odBoxOk 8
      ⟨963, 979, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_69 :
    m8b_13a_odBoxOk 8
      ⟨979, 995, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_70 :
    m8b_13a_odBoxOk 8
      ⟨995, 1011, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_71 :
    m8b_13a_odBoxOk 8
      ⟨1011, 1027, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_72 :
    m8b_13a_odBoxOk 8
      ⟨1027, 1043, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_73 :
    m8b_13a_odBoxOk 8
      ⟨1043, 1059, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_74 :
    m8b_13a_odBoxOk 8
      ⟨1059, 1075, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_75 :
    m8b_13a_odBoxOk 8
      ⟨1075, 1091, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_76 :
    m8b_13a_odBoxOk 8
      ⟨1091, 1107, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_77 :
    m8b_13a_odBoxOk 8
      ⟨1107, 1123, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_78 :
    m8b_13a_odBoxOk 8
      ⟨1123, 1139, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_79 :
    m8b_13a_odBoxOk 8
      ⟨1139, 1155, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_80 :
    m8b_13a_odBoxOk 8
      ⟨1155, 1171, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_81 :
    m8b_13a_odBoxOk 8
      ⟨1171, 1187, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_82 :
    m8b_13a_odBoxOk 8
      ⟨1187, 1203, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_83 :
    m8b_13a_odBoxOk 8
      ⟨1203, 1219, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_84 :
    m8b_13a_odBoxOk 8
      ⟨1219, 1251, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_85 :
    m8b_13a_odBoxOk 8
      ⟨1251, 1283, 64, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_86 :
    m8b_13a_odBoxOk 8
      ⟨1283, 1315, 64, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_87 :
    m8b_13a_odBoxOk 8
      ⟨1315, 1347, 64, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_88 :
    m8b_13a_odBoxOk 8
      ⟨1347, 1379, 64, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_89 :
    m8b_13a_odBoxOk 8
      ⟨1379, 1411, 64, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_90 :
    m8b_13a_odBoxOk 8
      ⟨1411, 1443, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_91 :
    m8b_13a_odBoxOk 8
      ⟨1443, 1475, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_92 :
    m8b_13a_odBoxOk 8
      ⟨1475, 1507, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_93 :
    m8b_13a_odBoxOk 8
      ⟨1507, 1539, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_94 :
    m8b_13a_odBoxOk 8
      ⟨1539, 1571, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_95 :
    m8b_13a_odBoxOk 8
      ⟨1571, 1603, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_96 :
    m8b_13a_odBoxOk 8
      ⟨1603, 1635, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_97 :
    m8b_13a_odBoxOk 8
      ⟨1635, 1667, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_98 :
    m8b_13a_odBoxOk 8
      ⟨1667, 1699, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_99 :
    m8b_13a_odBoxOk 8
      ⟨1699, 1763, 64, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_100 :
    m8b_13a_odBoxOk 8
      ⟨1763, 1827, 64, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_101 :
    m8b_13a_odBoxOk 8
      ⟨1827, 1891, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_102 :
    m8b_13a_odBoxOk 8
      ⟨1891, 1955, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_103 :
    m8b_13a_odBoxOk 8
      ⟨1955, 2019, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_104 :
    m8b_13a_odBoxOk 8
      ⟨2019, 2083, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_105 :
    m8b_13a_odBoxOk 8
      ⟨2083, 2147, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_106 :
    m8b_13a_odBoxOk 8
      ⟨2147, 2211, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_107 :
    m8b_13a_odBoxOk 8
      ⟨2211, 2275, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_108 :
    m8b_13a_odBoxOk 8
      ⟨2275, 2339, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_109 :
    m8b_13a_odBoxOk 8
      ⟨2339, 2403, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_110 :
    m8b_13a_odBoxOk 8
      ⟨2403, 2467, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_111 :
    m8b_13a_odBoxOk 8
      ⟨2467, 2531, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_112 :
    m8b_13a_odBoxOk 8
      ⟨2531, 2595, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_113 :
    m8b_13a_odBoxOk 8
      ⟨2595, 2723, 64, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_114 :
    m8b_13a_odBoxOk 8
      ⟨2723, 2851, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_115 :
    m8b_13a_odBoxOk 8
      ⟨5702, 5923, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_116 :
    m8b_13a_odBoxOk 8
      ⟨5923, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_13a_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13a_pPos m8b_13a_pNeg m8b_13a_pPosCol m8b_13a_pNegCol
      1030 1032 2690 2695 2000 8
      48 1
      859 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13a_pPos m8b_13a_pNeg m8b_13a_pPosCol m8b_13a_pNegCol
      1030 1032 2690 2695 2000 8
      48 1
      9 1 (m8b_13a_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_59 <|
  hr
private theorem m8b_13a_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13a_pPos m8b_13a_pNeg m8b_13a_pPosCol m8b_13a_pNegCol
      1030 1032 2690 2695 2000 8
      48 1
      859 64 m8b_13a_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_13a_od8_116 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_13a_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_13a_pPos m8b_13a_pNeg m8b_13a_pPosCol m8b_13a_pNegCol
      1030 1032 2690 2695 2000 8
      48 1
      9 1 m8b_13a_od8_boxes = true :=
  m8b_13a_od8_ok_s0 <|
  m8b_13a_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
