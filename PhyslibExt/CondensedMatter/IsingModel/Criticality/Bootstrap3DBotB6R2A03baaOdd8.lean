/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A03baaCore

/-!
# Mixed Odd Chunk 8 for `[0.517525,0.517613]x[1.398,1.39825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6r2a_03baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2a_03baa_od8_0 :
    b6r2a_03baa_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_1 :
    b6r2a_03baa_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_2 :
    b6r2a_03baa_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_3 :
    b6r2a_03baa_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_4 :
    b6r2a_03baa_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_5 :
    b6r2a_03baa_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_6 :
    b6r2a_03baa_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_7 :
    b6r2a_03baa_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_8 :
    b6r2a_03baa_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_9 :
    b6r2a_03baa_odBoxOk 8
      ⟨156, 157, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_10 :
    b6r2a_03baa_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_11 :
    b6r2a_03baa_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_12 :
    b6r2a_03baa_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_13 :
    b6r2a_03baa_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_14 :
    b6r2a_03baa_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_15 :
    b6r2a_03baa_odBoxOk 8
      ⟨319, 320, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_16 :
    b6r2a_03baa_odBoxOk 8
      ⟨320, 321, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_17 :
    b6r2a_03baa_odBoxOk 8
      ⟨642, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_18 :
    b6r2a_03baa_odBoxOk 8
      ⟨643, 644, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_19 :
    b6r2a_03baa_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_20 :
    b6r2a_03baa_odBoxOk 8
      ⟨645, 646, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_21 :
    b6r2a_03baa_odBoxOk 8
      ⟨646, 647, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_22 :
    b6r2a_03baa_odBoxOk 8
      ⟨1294, 1295, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_23 :
    b6r2a_03baa_odBoxOk 8
      ⟨1295, 1296, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_24 :
    b6r2a_03baa_odBoxOk 8
      ⟨1296, 1297, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_25 :
    b6r2a_03baa_odBoxOk 8
      ⟨1297, 1298, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_26 :
    b6r2a_03baa_odBoxOk 8
      ⟨1298, 1299, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_27 :
    b6r2a_03baa_odBoxOk 8
      ⟨1299, 1300, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_28 :
    b6r2a_03baa_odBoxOk 8
      ⟨650, 651, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_29 :
    b6r2a_03baa_odBoxOk 8
      ⟨651, 652, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_30 :
    b6r2a_03baa_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_31 :
    b6r2a_03baa_odBoxOk 8
      ⟨653, 654, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_32 :
    b6r2a_03baa_odBoxOk 8
      ⟨654, 655, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_33 :
    b6r2a_03baa_odBoxOk 8
      ⟨655, 657, 64, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_34 :
    b6r2a_03baa_odBoxOk 8
      ⟨657, 659, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_35 :
    b6r2a_03baa_odBoxOk 8
      ⟨659, 661, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_36 :
    b6r2a_03baa_odBoxOk 8
      ⟨661, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_37 :
    b6r2a_03baa_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_38 :
    b6r2a_03baa_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_39 :
    b6r2a_03baa_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_40 :
    b6r2a_03baa_odBoxOk 8
      ⟨669, 671, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_41 :
    b6r2a_03baa_odBoxOk 8
      ⟨671, 675, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_42 :
    b6r2a_03baa_odBoxOk 8
      ⟨675, 679, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_43 :
    b6r2a_03baa_odBoxOk 8
      ⟨679, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_44 :
    b6r2a_03baa_odBoxOk 8
      ⟨683, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_45 :
    b6r2a_03baa_odBoxOk 8
      ⟨687, 691, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_46 :
    b6r2a_03baa_odBoxOk 8
      ⟨691, 695, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_47 :
    b6r2a_03baa_odBoxOk 8
      ⟨695, 699, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_48 :
    b6r2a_03baa_odBoxOk 8
      ⟨699, 703, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_49 :
    b6r2a_03baa_odBoxOk 8
      ⟨703, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_50 :
    b6r2a_03baa_odBoxOk 8
      ⟨707, 711, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_51 :
    b6r2a_03baa_odBoxOk 8
      ⟨711, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_52 :
    b6r2a_03baa_odBoxOk 8
      ⟨715, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_53 :
    b6r2a_03baa_odBoxOk 8
      ⟨719, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_54 :
    b6r2a_03baa_odBoxOk 8
      ⟨723, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_55 :
    b6r2a_03baa_odBoxOk 8
      ⟨727, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_56 :
    b6r2a_03baa_odBoxOk 8
      ⟨731, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_57 :
    b6r2a_03baa_odBoxOk 8
      ⟨735, 743, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_58 :
    b6r2a_03baa_odBoxOk 8
      ⟨743, 751, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_59 :
    b6r2a_03baa_odBoxOk 8
      ⟨751, 759, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_60 :
    b6r2a_03baa_odBoxOk 8
      ⟨759, 767, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_61 :
    b6r2a_03baa_odBoxOk 8
      ⟨767, 775, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_62 :
    b6r2a_03baa_odBoxOk 8
      ⟨775, 783, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_63 :
    b6r2a_03baa_odBoxOk 8
      ⟨783, 791, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_64 :
    b6r2a_03baa_odBoxOk 8
      ⟨791, 799, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_65 :
    b6r2a_03baa_odBoxOk 8
      ⟨799, 807, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_66 :
    b6r2a_03baa_odBoxOk 8
      ⟨807, 815, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_67 :
    b6r2a_03baa_odBoxOk 8
      ⟨815, 823, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_68 :
    b6r2a_03baa_odBoxOk 8
      ⟨823, 831, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_69 :
    b6r2a_03baa_odBoxOk 8
      ⟨831, 839, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_70 :
    b6r2a_03baa_odBoxOk 8
      ⟨839, 847, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_71 :
    b6r2a_03baa_odBoxOk 8
      ⟨847, 855, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_72 :
    b6r2a_03baa_odBoxOk 8
      ⟨855, 863, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_73 :
    b6r2a_03baa_odBoxOk 8
      ⟨863, 871, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_74 :
    b6r2a_03baa_odBoxOk 8
      ⟨871, 879, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_75 :
    b6r2a_03baa_odBoxOk 8
      ⟨879, 887, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_76 :
    b6r2a_03baa_odBoxOk 8
      ⟨887, 895, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_77 :
    b6r2a_03baa_odBoxOk 8
      ⟨895, 903, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_78 :
    b6r2a_03baa_odBoxOk 8
      ⟨903, 911, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_79 :
    b6r2a_03baa_odBoxOk 8
      ⟨911, 919, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_80 :
    b6r2a_03baa_odBoxOk 8
      ⟨919, 927, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_81 :
    b6r2a_03baa_odBoxOk 8
      ⟨927, 935, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_82 :
    b6r2a_03baa_odBoxOk 8
      ⟨935, 943, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_83 :
    b6r2a_03baa_odBoxOk 8
      ⟨943, 951, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_84 :
    b6r2a_03baa_odBoxOk 8
      ⟨951, 959, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_85 :
    b6r2a_03baa_odBoxOk 8
      ⟨959, 975, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_86 :
    b6r2a_03baa_odBoxOk 8
      ⟨975, 991, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_87 :
    b6r2a_03baa_odBoxOk 8
      ⟨991, 1007, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_88 :
    b6r2a_03baa_odBoxOk 8
      ⟨1007, 1023, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_89 :
    b6r2a_03baa_odBoxOk 8
      ⟨1023, 1039, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_90 :
    b6r2a_03baa_odBoxOk 8
      ⟨1039, 1055, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_91 :
    b6r2a_03baa_odBoxOk 8
      ⟨1055, 1071, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_92 :
    b6r2a_03baa_odBoxOk 8
      ⟨1071, 1087, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_93 :
    b6r2a_03baa_odBoxOk 8
      ⟨1087, 1103, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_94 :
    b6r2a_03baa_odBoxOk 8
      ⟨1103, 1119, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_95 :
    b6r2a_03baa_odBoxOk 8
      ⟨1119, 1135, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_96 :
    b6r2a_03baa_odBoxOk 8
      ⟨1135, 1151, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_97 :
    b6r2a_03baa_odBoxOk 8
      ⟨1151, 1167, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_98 :
    b6r2a_03baa_odBoxOk 8
      ⟨1167, 1183, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_99 :
    b6r2a_03baa_odBoxOk 8
      ⟨1183, 1215, 64, 30, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_100 :
    b6r2a_03baa_odBoxOk 8
      ⟨1215, 1247, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_101 :
    b6r2a_03baa_odBoxOk 8
      ⟨1247, 1279, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_102 :
    b6r2a_03baa_odBoxOk 8
      ⟨1279, 1311, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_103 :
    b6r2a_03baa_odBoxOk 8
      ⟨1311, 1343, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_104 :
    b6r2a_03baa_odBoxOk 8
      ⟨1343, 1375, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_105 :
    b6r2a_03baa_odBoxOk 8
      ⟨1375, 1407, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_106 :
    b6r2a_03baa_odBoxOk 8
      ⟨1407, 1439, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_107 :
    b6r2a_03baa_odBoxOk 8
      ⟨1439, 1471, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_108 :
    b6r2a_03baa_odBoxOk 8
      ⟨1471, 1503, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_109 :
    b6r2a_03baa_odBoxOk 8
      ⟨1503, 1535, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_110 :
    b6r2a_03baa_odBoxOk 8
      ⟨1535, 1567, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_111 :
    b6r2a_03baa_odBoxOk 8
      ⟨1567, 1599, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_112 :
    b6r2a_03baa_odBoxOk 8
      ⟨1599, 1631, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_113 :
    b6r2a_03baa_odBoxOk 8
      ⟨1631, 1663, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_114 :
    b6r2a_03baa_odBoxOk 8
      ⟨1663, 1727, 64, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_115 :
    b6r2a_03baa_odBoxOk 8
      ⟨1727, 1791, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_116 :
    b6r2a_03baa_odBoxOk 8
      ⟨1791, 1855, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_117 :
    b6r2a_03baa_odBoxOk 8
      ⟨1855, 1919, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_118 :
    b6r2a_03baa_odBoxOk 8
      ⟨1919, 1983, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_119 :
    b6r2a_03baa_odBoxOk 8
      ⟨1983, 2047, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_120 :
    b6r2a_03baa_odBoxOk 8
      ⟨2047, 2111, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_121 :
    b6r2a_03baa_odBoxOk 8
      ⟨2111, 2175, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_122 :
    b6r2a_03baa_odBoxOk 8
      ⟨2175, 2239, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_123 :
    b6r2a_03baa_odBoxOk 8
      ⟨2239, 2303, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_124 :
    b6r2a_03baa_odBoxOk 8
      ⟨2303, 2367, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_125 :
    b6r2a_03baa_odBoxOk 8
      ⟨2367, 2431, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_126 :
    b6r2a_03baa_odBoxOk 8
      ⟨2431, 2495, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_127 :
    b6r2a_03baa_odBoxOk 8
      ⟨2495, 2559, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_128 :
    b6r2a_03baa_odBoxOk 8
      ⟨2559, 2623, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_129 :
    b6r2a_03baa_odBoxOk 8
      ⟨2623, 2687, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_130 :
    b6r2a_03baa_odBoxOk 8
      ⟨2687, 2751, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_131 :
    b6r2a_03baa_odBoxOk 8
      ⟨2751, 2879, 64, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_132 :
    b6r2a_03baa_odBoxOk 8
      ⟨5758, 5951, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_133 :
    b6r2a_03baa_odBoxOk 8
      ⟨5951, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03baa_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03baa_pPos b6r2a_03baa_pNeg b6r2a_03baa_pPosCol b6r2a_03baa_pNegCol
      41402 41409 111840 111860 80000 8
      48 1
      759 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03baa_pPos b6r2a_03baa_pNeg b6r2a_03baa_pPosCol b6r2a_03baa_pNegCol
      41402 41409 111840 111860 80000 8
      48 1
      9 1 (b6r2a_03baa_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_59 <|
  hr
private theorem b6r2a_03baa_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03baa_pPos b6r2a_03baa_pNeg b6r2a_03baa_pPosCol b6r2a_03baa_pNegCol
      41402 41409 111840 111860 80000 8
      48 1
      2047 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03baa_pPos b6r2a_03baa_pNeg b6r2a_03baa_pPosCol b6r2a_03baa_pNegCol
      41402 41409 111840 111860 80000 8
      48 1
      759 64 (b6r2a_03baa_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_119 <|
  hr
private theorem b6r2a_03baa_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03baa_pPos b6r2a_03baa_pNeg b6r2a_03baa_pPosCol b6r2a_03baa_pNegCol
      41402 41409 111840 111860 80000 8
      48 1
      2047 64 b6r2a_03baa_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03baa_od8_133 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2a_03baa_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03baa_pPos b6r2a_03baa_pNeg b6r2a_03baa_pPosCol b6r2a_03baa_pNegCol
      41402 41409 111840 111860 80000 8
      48 1
      9 1 b6r2a_03baa_od8_boxes = true :=
  b6r2a_03baa_od8_ok_s0 <|
  b6r2a_03baa_od8_ok_s1 <|
  b6r2a_03baa_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
