/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA00Core

/-!
# Mixed Odd Chunk 8 for `[0.515,0.516]x[1.36,1.361563]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9aaa_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_00_od8_0 :
    m9aaa_00_odBoxOk 8
      ⟨72, 73, 8, 39, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_1 :
    m9aaa_00_odBoxOk 8
      ⟨73, 74, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_2 :
    m9aaa_00_odBoxOk 8
      ⟨148, 149, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_3 :
    m9aaa_00_odBoxOk 8
      ⟨149, 150, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_4 :
    m9aaa_00_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_5 :
    m9aaa_00_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_6 :
    m9aaa_00_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_7 :
    m9aaa_00_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_8 :
    m9aaa_00_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_9 :
    m9aaa_00_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_10 :
    m9aaa_00_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_11 :
    m9aaa_00_odBoxOk 8
      ⟨314, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_12 :
    m9aaa_00_odBoxOk 8
      ⟨315, 316, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_13 :
    m9aaa_00_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_14 :
    m9aaa_00_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_15 :
    m9aaa_00_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_16 :
    m9aaa_00_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_17 :
    m9aaa_00_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_18 :
    m9aaa_00_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_19 :
    m9aaa_00_odBoxOk 8
      ⟨644, 645, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_20 :
    m9aaa_00_odBoxOk 8
      ⟨645, 646, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_21 :
    m9aaa_00_odBoxOk 8
      ⟨646, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_22 :
    m9aaa_00_odBoxOk 8
      ⟨647, 648, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_23 :
    m9aaa_00_odBoxOk 8
      ⟨648, 649, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_24 :
    m9aaa_00_odBoxOk 8
      ⟨649, 650, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_25 :
    m9aaa_00_odBoxOk 8
      ⟨650, 651, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_26 :
    m9aaa_00_odBoxOk 8
      ⟨651, 652, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_27 :
    m9aaa_00_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_28 :
    m9aaa_00_odBoxOk 8
      ⟨653, 654, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_29 :
    m9aaa_00_odBoxOk 8
      ⟨654, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_30 :
    m9aaa_00_odBoxOk 8
      ⟨655, 656, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_31 :
    m9aaa_00_odBoxOk 8
      ⟨656, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_32 :
    m9aaa_00_odBoxOk 8
      ⟨657, 658, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_33 :
    m9aaa_00_odBoxOk 8
      ⟨658, 659, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_34 :
    m9aaa_00_odBoxOk 8
      ⟨659, 661, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_35 :
    m9aaa_00_odBoxOk 8
      ⟨661, 663, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_36 :
    m9aaa_00_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_37 :
    m9aaa_00_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_38 :
    m9aaa_00_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_39 :
    m9aaa_00_odBoxOk 8
      ⟨669, 671, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_40 :
    m9aaa_00_odBoxOk 8
      ⟨671, 673, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_41 :
    m9aaa_00_odBoxOk 8
      ⟨673, 675, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_42 :
    m9aaa_00_odBoxOk 8
      ⟨675, 679, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_43 :
    m9aaa_00_odBoxOk 8
      ⟨679, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_44 :
    m9aaa_00_odBoxOk 8
      ⟨683, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_45 :
    m9aaa_00_odBoxOk 8
      ⟨687, 691, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_46 :
    m9aaa_00_odBoxOk 8
      ⟨691, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_47 :
    m9aaa_00_odBoxOk 8
      ⟨695, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_48 :
    m9aaa_00_odBoxOk 8
      ⟨699, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_49 :
    m9aaa_00_odBoxOk 8
      ⟨703, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_50 :
    m9aaa_00_odBoxOk 8
      ⟨707, 711, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_51 :
    m9aaa_00_odBoxOk 8
      ⟨711, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_52 :
    m9aaa_00_odBoxOk 8
      ⟨715, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_53 :
    m9aaa_00_odBoxOk 8
      ⟨719, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_54 :
    m9aaa_00_odBoxOk 8
      ⟨723, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_55 :
    m9aaa_00_odBoxOk 8
      ⟨727, 735, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_56 :
    m9aaa_00_odBoxOk 8
      ⟨735, 743, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_57 :
    m9aaa_00_odBoxOk 8
      ⟨743, 751, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_58 :
    m9aaa_00_odBoxOk 8
      ⟨751, 759, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_59 :
    m9aaa_00_odBoxOk 8
      ⟨759, 767, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_60 :
    m9aaa_00_odBoxOk 8
      ⟨767, 775, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_61 :
    m9aaa_00_odBoxOk 8
      ⟨775, 783, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_62 :
    m9aaa_00_odBoxOk 8
      ⟨783, 791, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_63 :
    m9aaa_00_odBoxOk 8
      ⟨791, 799, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_64 :
    m9aaa_00_odBoxOk 8
      ⟨799, 807, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_65 :
    m9aaa_00_odBoxOk 8
      ⟨807, 815, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_66 :
    m9aaa_00_odBoxOk 8
      ⟨815, 823, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_67 :
    m9aaa_00_odBoxOk 8
      ⟨823, 831, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_68 :
    m9aaa_00_odBoxOk 8
      ⟨831, 839, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_69 :
    m9aaa_00_odBoxOk 8
      ⟨839, 847, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_70 :
    m9aaa_00_odBoxOk 8
      ⟨847, 855, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_71 :
    m9aaa_00_odBoxOk 8
      ⟨855, 863, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_72 :
    m9aaa_00_odBoxOk 8
      ⟨863, 871, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_73 :
    m9aaa_00_odBoxOk 8
      ⟨871, 879, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_74 :
    m9aaa_00_odBoxOk 8
      ⟨879, 887, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_75 :
    m9aaa_00_odBoxOk 8
      ⟨887, 895, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_76 :
    m9aaa_00_odBoxOk 8
      ⟨895, 903, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_77 :
    m9aaa_00_odBoxOk 8
      ⟨903, 911, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_78 :
    m9aaa_00_odBoxOk 8
      ⟨911, 919, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_79 :
    m9aaa_00_odBoxOk 8
      ⟨919, 935, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_80 :
    m9aaa_00_odBoxOk 8
      ⟨935, 951, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_81 :
    m9aaa_00_odBoxOk 8
      ⟨951, 967, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_82 :
    m9aaa_00_odBoxOk 8
      ⟨967, 983, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_83 :
    m9aaa_00_odBoxOk 8
      ⟨983, 999, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_84 :
    m9aaa_00_odBoxOk 8
      ⟨999, 1015, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_85 :
    m9aaa_00_odBoxOk 8
      ⟨1015, 1031, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_86 :
    m9aaa_00_odBoxOk 8
      ⟨1031, 1047, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_87 :
    m9aaa_00_odBoxOk 8
      ⟨1047, 1063, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_88 :
    m9aaa_00_odBoxOk 8
      ⟨1063, 1079, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_89 :
    m9aaa_00_odBoxOk 8
      ⟨1079, 1095, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_90 :
    m9aaa_00_odBoxOk 8
      ⟨1095, 1111, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_91 :
    m9aaa_00_odBoxOk 8
      ⟨1111, 1127, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_92 :
    m9aaa_00_odBoxOk 8
      ⟨1127, 1143, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_93 :
    m9aaa_00_odBoxOk 8
      ⟨1143, 1159, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_94 :
    m9aaa_00_odBoxOk 8
      ⟨1159, 1175, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_95 :
    m9aaa_00_odBoxOk 8
      ⟨1175, 1191, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_96 :
    m9aaa_00_odBoxOk 8
      ⟨1191, 1207, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_97 :
    m9aaa_00_odBoxOk 8
      ⟨1207, 1223, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_98 :
    m9aaa_00_odBoxOk 8
      ⟨1223, 1255, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_99 :
    m9aaa_00_odBoxOk 8
      ⟨1255, 1287, 64, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_100 :
    m9aaa_00_odBoxOk 8
      ⟨1287, 1319, 64, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_101 :
    m9aaa_00_odBoxOk 8
      ⟨1319, 1351, 64, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_102 :
    m9aaa_00_odBoxOk 8
      ⟨1351, 1383, 64, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_103 :
    m9aaa_00_odBoxOk 8
      ⟨1383, 1415, 64, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_104 :
    m9aaa_00_odBoxOk 8
      ⟨1415, 1447, 64, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_105 :
    m9aaa_00_odBoxOk 8
      ⟨1447, 1479, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_106 :
    m9aaa_00_odBoxOk 8
      ⟨1479, 1511, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_107 :
    m9aaa_00_odBoxOk 8
      ⟨1511, 1543, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_108 :
    m9aaa_00_odBoxOk 8
      ⟨1543, 1575, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_109 :
    m9aaa_00_odBoxOk 8
      ⟨1575, 1607, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_110 :
    m9aaa_00_odBoxOk 8
      ⟨1607, 1639, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_111 :
    m9aaa_00_odBoxOk 8
      ⟨1639, 1671, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_112 :
    m9aaa_00_odBoxOk 8
      ⟨1671, 1703, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_113 :
    m9aaa_00_odBoxOk 8
      ⟨1703, 1735, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_114 :
    m9aaa_00_odBoxOk 8
      ⟨1735, 1799, 64, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_115 :
    m9aaa_00_odBoxOk 8
      ⟨1799, 1863, 64, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_116 :
    m9aaa_00_odBoxOk 8
      ⟨1863, 1927, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_117 :
    m9aaa_00_odBoxOk 8
      ⟨1927, 1991, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_118 :
    m9aaa_00_odBoxOk 8
      ⟨1991, 2055, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_119 :
    m9aaa_00_odBoxOk 8
      ⟨2055, 2119, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_120 :
    m9aaa_00_odBoxOk 8
      ⟨2119, 2183, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_121 :
    m9aaa_00_odBoxOk 8
      ⟨2183, 2247, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_122 :
    m9aaa_00_odBoxOk 8
      ⟨2247, 2311, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_123 :
    m9aaa_00_odBoxOk 8
      ⟨2311, 2375, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_124 :
    m9aaa_00_odBoxOk 8
      ⟨2375, 2439, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_125 :
    m9aaa_00_odBoxOk 8
      ⟨2439, 2503, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_126 :
    m9aaa_00_odBoxOk 8
      ⟨2503, 2567, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_127 :
    m9aaa_00_odBoxOk 8
      ⟨2567, 2631, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_128 :
    m9aaa_00_odBoxOk 8
      ⟨2631, 2695, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_129 :
    m9aaa_00_odBoxOk 8
      ⟨2695, 2823, 64, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_130 :
    m9aaa_00_odBoxOk 8
      ⟨5646, 5895, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_131 :
    m9aaa_00_odBoxOk 8
      ⟨5895, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_00_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_00_pPos m9aaa_00_pNeg m9aaa_00_pPosCol m9aaa_00_pNegCol
      8240 8256 21760 21785 16000 8
      48 1
      767 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_00_pPos m9aaa_00_pNeg m9aaa_00_pPosCol m9aaa_00_pNegCol
      8240 8256 21760 21785 16000 8
      48 1
      9 1 (m9aaa_00_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_59 <|
  hr
private theorem m9aaa_00_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_00_pPos m9aaa_00_pNeg m9aaa_00_pPosCol m9aaa_00_pNegCol
      8240 8256 21760 21785 16000 8
      48 1
      2119 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_00_pPos m9aaa_00_pNeg m9aaa_00_pPosCol m9aaa_00_pNegCol
      8240 8256 21760 21785 16000 8
      48 1
      767 64 (m9aaa_00_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_119 <|
  hr
private theorem m9aaa_00_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_00_pPos m9aaa_00_pNeg m9aaa_00_pPosCol m9aaa_00_pNegCol
      8240 8256 21760 21785 16000 8
      48 1
      2119 64 m9aaa_00_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_00_od8_131 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_00_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_00_pPos m9aaa_00_pNeg m9aaa_00_pPosCol m9aaa_00_pNegCol
      8240 8256 21760 21785 16000 8
      48 1
      9 1 m9aaa_00_od8_boxes = true :=
  m9aaa_00_od8_ok_s0 <|
  m9aaa_00_od8_ok_s1 <|
  m9aaa_00_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
