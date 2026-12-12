/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q02bbaaCore

/-!
# Mixed Odd Chunk 8 for `[0.51675,0.516875]x[1.3975,1.39775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t07q_02bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_02bbaa_od8_0 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_1 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_2 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_3 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_4 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_5 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_6 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_7 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_8 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨155, 156, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_9 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨156, 157, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_10 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨314, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_11 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_12 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_13 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨317, 318, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_14 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_15 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨319, 320, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_16 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨640, 641, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_17 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨641, 642, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_18 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨642, 643, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_19 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨643, 644, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_20 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨644, 645, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_21 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨645, 646, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_22 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1292, 1293, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_23 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1293, 1294, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_24 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1294, 1295, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_25 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1295, 1296, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_26 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1296, 1297, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_27 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1297, 1298, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_28 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨649, 650, 64, 38, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_29 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨650, 651, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_30 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨651, 652, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_31 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_32 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨653, 654, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_33 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨654, 655, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_34 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨655, 657, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_35 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨657, 659, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_36 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨659, 661, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_37 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨661, 663, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_38 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_39 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_40 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_41 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨669, 671, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_42 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨671, 675, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_43 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨675, 679, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_44 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨679, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_45 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨683, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_46 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨687, 691, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_47 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨691, 695, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_48 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨695, 699, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_49 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨699, 703, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_50 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨703, 707, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_51 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨707, 711, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_52 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨711, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_53 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨715, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_54 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨719, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_55 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨723, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_56 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨727, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_57 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨731, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_58 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨735, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_59 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨739, 747, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_60 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨747, 755, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_61 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨755, 763, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_62 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨763, 771, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_63 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨771, 779, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_64 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨779, 787, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_65 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨787, 795, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_66 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨795, 803, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_67 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨803, 811, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_68 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨811, 819, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_69 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨819, 827, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_70 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨827, 835, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_71 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨835, 843, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_72 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨843, 851, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_73 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨851, 859, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_74 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨859, 867, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_75 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨867, 875, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_76 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨875, 883, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_77 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨883, 891, 64, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_78 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨891, 907, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_79 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨907, 923, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_80 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨923, 939, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_81 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨939, 955, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_82 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨955, 971, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_83 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨971, 987, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_84 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨987, 1003, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_85 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1003, 1019, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_86 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1019, 1035, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_87 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1035, 1051, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_88 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1051, 1067, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_89 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1067, 1083, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_90 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1083, 1099, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_91 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1099, 1131, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_92 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1131, 1163, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_93 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1163, 1195, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_94 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1195, 1227, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_95 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1227, 1259, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_96 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1259, 1291, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_97 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1291, 1323, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_98 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1323, 1355, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_99 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1355, 1387, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_100 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1387, 1419, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_101 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1419, 1451, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_102 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1451, 1483, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_103 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1483, 1515, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_104 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1515, 1579, 64, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_105 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1579, 1643, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_106 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1643, 1707, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_107 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1707, 1771, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_108 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1771, 1835, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_109 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1835, 1899, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_110 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1899, 1963, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_111 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨1963, 2027, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_112 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨2027, 2091, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_113 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨2091, 2155, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_114 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨2155, 2219, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_115 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨2219, 2283, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_116 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨2283, 2347, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_117 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨2347, 2411, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_118 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨2411, 2539, 64, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_119 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨2539, 2667, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_120 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨2667, 2795, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_121 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨2795, 2923, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_122 :
    m9t07q_02bbaa_odBoxOk 8
      ⟨2923, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_02bbaa_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02bbaa_pPos m9t07q_02bbaa_pNeg m9t07q_02bbaa_pPosCol m9t07q_02bbaa_pNegCol
      4134 4135 11180 11182 8000 8
      48 1
      747 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02bbaa_pPos m9t07q_02bbaa_pNeg m9t07q_02bbaa_pPosCol m9t07q_02bbaa_pNegCol
      4134 4135 11180 11182 8000 8
      48 1
      9 1 (m9t07q_02bbaa_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_59 <|
  hr
private theorem m9t07q_02bbaa_od8_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02bbaa_pPos m9t07q_02bbaa_pNeg m9t07q_02bbaa_pPosCol m9t07q_02bbaa_pNegCol
      4134 4135 11180 11182 8000 8
      48 1
      2667 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02bbaa_pPos m9t07q_02bbaa_pNeg m9t07q_02bbaa_pPosCol m9t07q_02bbaa_pNegCol
      4134 4135 11180 11182 8000 8
      48 1
      747 64 (m9t07q_02bbaa_od8_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_119 <|
  hr
private theorem m9t07q_02bbaa_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02bbaa_pPos m9t07q_02bbaa_pNeg m9t07q_02bbaa_pPosCol m9t07q_02bbaa_pNegCol
      4134 4135 11180 11182 8000 8
      48 1
      2667 64 m9t07q_02bbaa_od8_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_02bbaa_od8_122 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07q_02bbaa_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_02bbaa_pPos m9t07q_02bbaa_pNeg m9t07q_02bbaa_pPosCol m9t07q_02bbaa_pNegCol
      4134 4135 11180 11182 8000 8
      48 1
      9 1 m9t07q_02bbaa_od8_boxes = true :=
  m9t07q_02bbaa_od8_ok_s0 <|
  m9t07q_02bbaa_od8_ok_s1 <|
  m9t07q_02bbaa_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
