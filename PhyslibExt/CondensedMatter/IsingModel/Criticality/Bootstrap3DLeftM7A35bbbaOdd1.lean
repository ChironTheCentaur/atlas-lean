/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A35bbbaCore

/-!
# Mixed Odd Chunk 1 for `[0.51425,0.514625]x[1.28875,1.29]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m7a_35bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_35bbba_od1_0 :
    m7a_35bbba_odBoxOk 1
      ⟨256, 257, 128, 46, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_1 :
    m7a_35bbba_odBoxOk 1
      ⟨257, 259, 128, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_2 :
    m7a_35bbba_odBoxOk 1
      ⟨259, 263, 128, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_3 :
    m7a_35bbba_odBoxOk 1
      ⟨263, 267, 128, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_4 :
    m7a_35bbba_odBoxOk 1
      ⟨267, 271, 128, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_5 :
    m7a_35bbba_odBoxOk 1
      ⟨271, 279, 128, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_6 :
    m7a_35bbba_odBoxOk 1
      ⟨279, 287, 128, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_7 :
    m7a_35bbba_odBoxOk 1
      ⟨287, 295, 128, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_8 :
    m7a_35bbba_odBoxOk 1
      ⟨295, 303, 128, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_9 :
    m7a_35bbba_odBoxOk 1
      ⟨303, 311, 128, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_10 :
    m7a_35bbba_odBoxOk 1
      ⟨311, 319, 128, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_11 :
    m7a_35bbba_odBoxOk 1
      ⟨319, 327, 128, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_12 :
    m7a_35bbba_odBoxOk 1
      ⟨327, 335, 128, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_13 :
    m7a_35bbba_odBoxOk 1
      ⟨335, 343, 128, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_14 :
    m7a_35bbba_odBoxOk 1
      ⟨343, 351, 128, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_15 :
    m7a_35bbba_odBoxOk 1
      ⟨351, 359, 128, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_16 :
    m7a_35bbba_odBoxOk 1
      ⟨359, 367, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_17 :
    m7a_35bbba_odBoxOk 1
      ⟨367, 375, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_18 :
    m7a_35bbba_odBoxOk 1
      ⟨375, 383, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_19 :
    m7a_35bbba_odBoxOk 1
      ⟨383, 391, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_20 :
    m7a_35bbba_odBoxOk 1
      ⟨391, 399, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_21 :
    m7a_35bbba_odBoxOk 1
      ⟨399, 407, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_22 :
    m7a_35bbba_odBoxOk 1
      ⟨407, 415, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_23 :
    m7a_35bbba_odBoxOk 1
      ⟨415, 431, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_24 :
    m7a_35bbba_odBoxOk 1
      ⟨431, 447, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_25 :
    m7a_35bbba_odBoxOk 1
      ⟨447, 463, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_26 :
    m7a_35bbba_odBoxOk 1
      ⟨463, 479, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_27 :
    m7a_35bbba_odBoxOk 1
      ⟨479, 495, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_28 :
    m7a_35bbba_odBoxOk 1
      ⟨495, 511, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_29 :
    m7a_35bbba_odBoxOk 1
      ⟨511, 527, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_30 :
    m7a_35bbba_odBoxOk 1
      ⟨527, 543, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_31 :
    m7a_35bbba_odBoxOk 1
      ⟨543, 559, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_32 :
    m7a_35bbba_odBoxOk 1
      ⟨559, 575, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_33 :
    m7a_35bbba_odBoxOk 1
      ⟨575, 591, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_34 :
    m7a_35bbba_odBoxOk 1
      ⟨591, 607, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_35 :
    m7a_35bbba_odBoxOk 1
      ⟨607, 623, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_36 :
    m7a_35bbba_odBoxOk 1
      ⟨623, 639, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_37 :
    m7a_35bbba_odBoxOk 1
      ⟨639, 655, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_38 :
    m7a_35bbba_odBoxOk 1
      ⟨655, 671, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_39 :
    m7a_35bbba_odBoxOk 1
      ⟨671, 687, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_40 :
    m7a_35bbba_odBoxOk 1
      ⟨687, 703, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_41 :
    m7a_35bbba_odBoxOk 1
      ⟨703, 719, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_42 :
    m7a_35bbba_odBoxOk 1
      ⟨719, 735, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_43 :
    m7a_35bbba_odBoxOk 1
      ⟨735, 751, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_44 :
    m7a_35bbba_odBoxOk 1
      ⟨751, 767, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_45 :
    m7a_35bbba_odBoxOk 1
      ⟨767, 783, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_46 :
    m7a_35bbba_odBoxOk 1
      ⟨783, 799, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_47 :
    m7a_35bbba_odBoxOk 1
      ⟨799, 815, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_48 :
    m7a_35bbba_odBoxOk 1
      ⟨815, 831, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_49 :
    m7a_35bbba_odBoxOk 1
      ⟨831, 847, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_50 :
    m7a_35bbba_odBoxOk 1
      ⟨847, 863, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_51 :
    m7a_35bbba_odBoxOk 1
      ⟨863, 879, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_52 :
    m7a_35bbba_odBoxOk 1
      ⟨879, 895, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_53 :
    m7a_35bbba_odBoxOk 1
      ⟨895, 911, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_54 :
    m7a_35bbba_odBoxOk 1
      ⟨911, 927, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_55 :
    m7a_35bbba_odBoxOk 1
      ⟨927, 943, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_56 :
    m7a_35bbba_odBoxOk 1
      ⟨943, 959, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_57 :
    m7a_35bbba_odBoxOk 1
      ⟨959, 975, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_58 :
    m7a_35bbba_odBoxOk 1
      ⟨975, 991, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_59 :
    m7a_35bbba_odBoxOk 1
      ⟨991, 1007, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_60 :
    m7a_35bbba_odBoxOk 1
      ⟨1007, 1023, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_61 :
    m7a_35bbba_odBoxOk 1
      ⟨1023, 1039, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_62 :
    m7a_35bbba_odBoxOk 1
      ⟨1039, 1055, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_63 :
    m7a_35bbba_odBoxOk 1
      ⟨1055, 1071, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_64 :
    m7a_35bbba_odBoxOk 1
      ⟨1071, 1087, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_65 :
    m7a_35bbba_odBoxOk 1
      ⟨1087, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_66 :
    m7a_35bbba_odBoxOk 1
      ⟨1103, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_67 :
    m7a_35bbba_odBoxOk 1
      ⟨1119, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_68 :
    m7a_35bbba_odBoxOk 1
      ⟨1135, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_69 :
    m7a_35bbba_odBoxOk 1
      ⟨1151, 1167, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_70 :
    m7a_35bbba_odBoxOk 1
      ⟨1167, 1183, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_71 :
    m7a_35bbba_odBoxOk 1
      ⟨1183, 1199, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_72 :
    m7a_35bbba_odBoxOk 1
      ⟨1199, 1215, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_73 :
    m7a_35bbba_odBoxOk 1
      ⟨1215, 1231, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_74 :
    m7a_35bbba_odBoxOk 1
      ⟨1231, 1247, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_75 :
    m7a_35bbba_odBoxOk 1
      ⟨1247, 1263, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_76 :
    m7a_35bbba_odBoxOk 1
      ⟨1263, 1279, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_77 :
    m7a_35bbba_odBoxOk 1
      ⟨1279, 1311, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_78 :
    m7a_35bbba_odBoxOk 1
      ⟨1311, 1343, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_79 :
    m7a_35bbba_odBoxOk 1
      ⟨1343, 1375, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_80 :
    m7a_35bbba_odBoxOk 1
      ⟨1375, 1407, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_81 :
    m7a_35bbba_odBoxOk 1
      ⟨1407, 1439, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_82 :
    m7a_35bbba_odBoxOk 1
      ⟨1439, 1471, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_83 :
    m7a_35bbba_odBoxOk 1
      ⟨1471, 1503, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_84 :
    m7a_35bbba_odBoxOk 1
      ⟨1503, 1535, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_85 :
    m7a_35bbba_odBoxOk 1
      ⟨1535, 1567, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_86 :
    m7a_35bbba_odBoxOk 1
      ⟨1567, 1599, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_87 :
    m7a_35bbba_odBoxOk 1
      ⟨1599, 1631, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_88 :
    m7a_35bbba_odBoxOk 1
      ⟨1631, 1663, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_89 :
    m7a_35bbba_odBoxOk 1
      ⟨1663, 1695, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_90 :
    m7a_35bbba_odBoxOk 1
      ⟨1695, 1727, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_91 :
    m7a_35bbba_odBoxOk 1
      ⟨1727, 1791, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_92 :
    m7a_35bbba_odBoxOk 1
      ⟨1791, 1855, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_93 :
    m7a_35bbba_odBoxOk 1
      ⟨1855, 1919, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_94 :
    m7a_35bbba_odBoxOk 1
      ⟨1919, 1983, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_95 :
    m7a_35bbba_odBoxOk 1
      ⟨1983, 2047, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_96 :
    m7a_35bbba_odBoxOk 1
      ⟨2047, 2111, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_97 :
    m7a_35bbba_odBoxOk 1
      ⟨2111, 2175, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_98 :
    m7a_35bbba_odBoxOk 1
      ⟨2175, 2239, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_99 :
    m7a_35bbba_odBoxOk 1
      ⟨2239, 2303, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_100 :
    m7a_35bbba_odBoxOk 1
      ⟨2303, 2367, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_101 :
    m7a_35bbba_odBoxOk 1
      ⟨2367, 2431, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_102 :
    m7a_35bbba_odBoxOk 1
      ⟨2431, 2495, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_103 :
    m7a_35bbba_odBoxOk 1
      ⟨2495, 2559, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_104 :
    m7a_35bbba_odBoxOk 1
      ⟨2559, 2687, 128, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_105 :
    m7a_35bbba_odBoxOk 1
      ⟨2687, 2815, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_106 :
    m7a_35bbba_odBoxOk 1
      ⟨2815, 2943, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_107 :
    m7a_35bbba_odBoxOk 1
      ⟨2943, 3071, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_108 :
    m7a_35bbba_odBoxOk 1
      ⟨3071, 3199, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_109 :
    m7a_35bbba_odBoxOk 1
      ⟨3199, 3327, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_110 :
    m7a_35bbba_odBoxOk 1
      ⟨3327, 3455, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_111 :
    m7a_35bbba_odBoxOk 1
      ⟨3455, 3583, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_112 :
    m7a_35bbba_odBoxOk 1
      ⟨3583, 3711, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_113 :
    m7a_35bbba_odBoxOk 1
      ⟨3711, 3839, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_114 :
    m7a_35bbba_odBoxOk 1
      ⟨3839, 3967, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_115 :
    m7a_35bbba_odBoxOk 1
      ⟨3967, 4095, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_116 :
    m7a_35bbba_odBoxOk 1
      ⟨4095, 4351, 128, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_117 :
    m7a_35bbba_odBoxOk 1
      ⟨4351, 4607, 128, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_118 :
    m7a_35bbba_odBoxOk 1
      ⟨4607, 4863, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_119 :
    m7a_35bbba_odBoxOk 1
      ⟨4863, 5119, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_120 :
    m7a_35bbba_odBoxOk 1
      ⟨5119, 5375, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_121 :
    m7a_35bbba_odBoxOk 1
      ⟨5375, 5631, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_122 :
    m7a_35bbba_odBoxOk 1
      ⟨5631, 5887, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_123 :
    m7a_35bbba_odBoxOk 1
      ⟨5887, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bbba_pPos m7a_35bbba_pNeg m7a_35bbba_pPosCol m7a_35bbba_pNegCol
      4114 4117 10310 10320 8000 1
      48 1
      1007 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bbba_pPos m7a_35bbba_pNeg m7a_35bbba_pPosCol m7a_35bbba_pNegCol
      4114 4117 10310 10320 8000 1
      48 1
      2 1 (m7a_35bbba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_59 <|
  hr
private theorem m7a_35bbba_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bbba_pPos m7a_35bbba_pNeg m7a_35bbba_pPosCol m7a_35bbba_pNegCol
      4114 4117 10310 10320 8000 1
      48 1
      5119 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bbba_pPos m7a_35bbba_pNeg m7a_35bbba_pPosCol m7a_35bbba_pNegCol
      4114 4117 10310 10320 8000 1
      48 1
      1007 128 (m7a_35bbba_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_119 <|
  hr
private theorem m7a_35bbba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bbba_pPos m7a_35bbba_pNeg m7a_35bbba_pPosCol m7a_35bbba_pNegCol
      4114 4117 10310 10320 8000 1
      48 1
      5119 128 m7a_35bbba_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbba_od1_123 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_35bbba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bbba_pPos m7a_35bbba_pNeg m7a_35bbba_pPosCol m7a_35bbba_pNegCol
      4114 4117 10310 10320 8000 1
      48 1
      2 1 m7a_35bbba_od1_boxes = true :=
  m7a_35bbba_od1_ok_s0 <|
  m7a_35bbba_od1_ok_s1 <|
  m7a_35bbba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
