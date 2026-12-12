/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaCore

/-!
# Mixed Odd Chunk 8 for `[0.517,0.51735]x[1.37375,1.374375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b4_10babaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10babaa_od8_0 :
    b4_10babaa_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_1 :
    b4_10babaa_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_2 :
    b4_10babaa_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_3 :
    b4_10babaa_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_4 :
    b4_10babaa_odBoxOk 8
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_5 :
    b4_10babaa_odBoxOk 8
      ⟨153, 154, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_6 :
    b4_10babaa_odBoxOk 8
      ⟨154, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_7 :
    b4_10babaa_odBoxOk 8
      ⟨155, 156, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_8 :
    b4_10babaa_odBoxOk 8
      ⟨156, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_9 :
    b4_10babaa_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_10 :
    b4_10babaa_odBoxOk 8
      ⟨158, 159, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_11 :
    b4_10babaa_odBoxOk 8
      ⟨318, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_12 :
    b4_10babaa_odBoxOk 8
      ⟨319, 320, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_13 :
    b4_10babaa_odBoxOk 8
      ⟨320, 321, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_14 :
    b4_10babaa_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_15 :
    b4_10babaa_odBoxOk 8
      ⟨322, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_16 :
    b4_10babaa_odBoxOk 8
      ⟨323, 324, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_17 :
    b4_10babaa_odBoxOk 8
      ⟨324, 325, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_18 :
    b4_10babaa_odBoxOk 8
      ⟨650, 651, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_19 :
    b4_10babaa_odBoxOk 8
      ⟨651, 652, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_20 :
    b4_10babaa_odBoxOk 8
      ⟨652, 653, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_21 :
    b4_10babaa_odBoxOk 8
      ⟨653, 654, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_22 :
    b4_10babaa_odBoxOk 8
      ⟨654, 655, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_23 :
    b4_10babaa_odBoxOk 8
      ⟨655, 656, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_24 :
    b4_10babaa_odBoxOk 8
      ⟨656, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_25 :
    b4_10babaa_odBoxOk 8
      ⟨657, 658, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_26 :
    b4_10babaa_odBoxOk 8
      ⟨658, 659, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_27 :
    b4_10babaa_odBoxOk 8
      ⟨659, 660, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_28 :
    b4_10babaa_odBoxOk 8
      ⟨660, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_29 :
    b4_10babaa_odBoxOk 8
      ⟨661, 663, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_30 :
    b4_10babaa_odBoxOk 8
      ⟨663, 665, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_31 :
    b4_10babaa_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_32 :
    b4_10babaa_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_33 :
    b4_10babaa_odBoxOk 8
      ⟨669, 671, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_34 :
    b4_10babaa_odBoxOk 8
      ⟨671, 673, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_35 :
    b4_10babaa_odBoxOk 8
      ⟨673, 675, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_36 :
    b4_10babaa_odBoxOk 8
      ⟨675, 679, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_37 :
    b4_10babaa_odBoxOk 8
      ⟨679, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_38 :
    b4_10babaa_odBoxOk 8
      ⟨683, 687, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_39 :
    b4_10babaa_odBoxOk 8
      ⟨687, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_40 :
    b4_10babaa_odBoxOk 8
      ⟨691, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_41 :
    b4_10babaa_odBoxOk 8
      ⟨695, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_42 :
    b4_10babaa_odBoxOk 8
      ⟨699, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_43 :
    b4_10babaa_odBoxOk 8
      ⟨703, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_44 :
    b4_10babaa_odBoxOk 8
      ⟨707, 711, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_45 :
    b4_10babaa_odBoxOk 8
      ⟨711, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_46 :
    b4_10babaa_odBoxOk 8
      ⟨715, 723, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_47 :
    b4_10babaa_odBoxOk 8
      ⟨723, 731, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_48 :
    b4_10babaa_odBoxOk 8
      ⟨731, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_49 :
    b4_10babaa_odBoxOk 8
      ⟨739, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_50 :
    b4_10babaa_odBoxOk 8
      ⟨747, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_51 :
    b4_10babaa_odBoxOk 8
      ⟨755, 763, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_52 :
    b4_10babaa_odBoxOk 8
      ⟨763, 771, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_53 :
    b4_10babaa_odBoxOk 8
      ⟨771, 779, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_54 :
    b4_10babaa_odBoxOk 8
      ⟨779, 787, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_55 :
    b4_10babaa_odBoxOk 8
      ⟨787, 795, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_56 :
    b4_10babaa_odBoxOk 8
      ⟨795, 803, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_57 :
    b4_10babaa_odBoxOk 8
      ⟨803, 811, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_58 :
    b4_10babaa_odBoxOk 8
      ⟨811, 819, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_59 :
    b4_10babaa_odBoxOk 8
      ⟨819, 827, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_60 :
    b4_10babaa_odBoxOk 8
      ⟨827, 835, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_61 :
    b4_10babaa_odBoxOk 8
      ⟨835, 843, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_62 :
    b4_10babaa_odBoxOk 8
      ⟨843, 851, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_63 :
    b4_10babaa_odBoxOk 8
      ⟨851, 859, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_64 :
    b4_10babaa_odBoxOk 8
      ⟨859, 867, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_65 :
    b4_10babaa_odBoxOk 8
      ⟨867, 875, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_66 :
    b4_10babaa_odBoxOk 8
      ⟨875, 891, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_67 :
    b4_10babaa_odBoxOk 8
      ⟨891, 907, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_68 :
    b4_10babaa_odBoxOk 8
      ⟨907, 923, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_69 :
    b4_10babaa_odBoxOk 8
      ⟨923, 939, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_70 :
    b4_10babaa_odBoxOk 8
      ⟨939, 955, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_71 :
    b4_10babaa_odBoxOk 8
      ⟨955, 971, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_72 :
    b4_10babaa_odBoxOk 8
      ⟨971, 987, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_73 :
    b4_10babaa_odBoxOk 8
      ⟨987, 1003, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_74 :
    b4_10babaa_odBoxOk 8
      ⟨1003, 1019, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_75 :
    b4_10babaa_odBoxOk 8
      ⟨1019, 1035, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_76 :
    b4_10babaa_odBoxOk 8
      ⟨1035, 1051, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_77 :
    b4_10babaa_odBoxOk 8
      ⟨1051, 1067, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_78 :
    b4_10babaa_odBoxOk 8
      ⟨1067, 1083, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_79 :
    b4_10babaa_odBoxOk 8
      ⟨1083, 1099, 64, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_80 :
    b4_10babaa_odBoxOk 8
      ⟨1099, 1115, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_81 :
    b4_10babaa_odBoxOk 8
      ⟨1115, 1131, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_82 :
    b4_10babaa_odBoxOk 8
      ⟨1131, 1147, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_83 :
    b4_10babaa_odBoxOk 8
      ⟨1147, 1163, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_84 :
    b4_10babaa_odBoxOk 8
      ⟨1163, 1179, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_85 :
    b4_10babaa_odBoxOk 8
      ⟨1179, 1195, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_86 :
    b4_10babaa_odBoxOk 8
      ⟨1195, 1211, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_87 :
    b4_10babaa_odBoxOk 8
      ⟨1211, 1243, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_88 :
    b4_10babaa_odBoxOk 8
      ⟨1243, 1275, 64, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_89 :
    b4_10babaa_odBoxOk 8
      ⟨1275, 1307, 64, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_90 :
    b4_10babaa_odBoxOk 8
      ⟨1307, 1339, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_91 :
    b4_10babaa_odBoxOk 8
      ⟨1339, 1371, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_92 :
    b4_10babaa_odBoxOk 8
      ⟨1371, 1403, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_93 :
    b4_10babaa_odBoxOk 8
      ⟨1403, 1435, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_94 :
    b4_10babaa_odBoxOk 8
      ⟨1435, 1467, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_95 :
    b4_10babaa_odBoxOk 8
      ⟨1467, 1499, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_96 :
    b4_10babaa_odBoxOk 8
      ⟨1499, 1531, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_97 :
    b4_10babaa_odBoxOk 8
      ⟨1531, 1563, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_98 :
    b4_10babaa_odBoxOk 8
      ⟨1563, 1595, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_99 :
    b4_10babaa_odBoxOk 8
      ⟨1595, 1627, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_100 :
    b4_10babaa_odBoxOk 8
      ⟨1627, 1659, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_101 :
    b4_10babaa_odBoxOk 8
      ⟨1659, 1691, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_102 :
    b4_10babaa_odBoxOk 8
      ⟨1691, 1755, 64, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_103 :
    b4_10babaa_odBoxOk 8
      ⟨1755, 1819, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_104 :
    b4_10babaa_odBoxOk 8
      ⟨1819, 1883, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_105 :
    b4_10babaa_odBoxOk 8
      ⟨1883, 1947, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_106 :
    b4_10babaa_odBoxOk 8
      ⟨1947, 2011, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_107 :
    b4_10babaa_odBoxOk 8
      ⟨2011, 2075, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_108 :
    b4_10babaa_odBoxOk 8
      ⟨2075, 2139, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_109 :
    b4_10babaa_odBoxOk 8
      ⟨2139, 2203, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_110 :
    b4_10babaa_odBoxOk 8
      ⟨2203, 2267, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_111 :
    b4_10babaa_odBoxOk 8
      ⟨2267, 2331, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_112 :
    b4_10babaa_odBoxOk 8
      ⟨2331, 2395, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_113 :
    b4_10babaa_odBoxOk 8
      ⟨2395, 2459, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_114 :
    b4_10babaa_odBoxOk 8
      ⟨2459, 2523, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_115 :
    b4_10babaa_odBoxOk 8
      ⟨2523, 2587, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_116 :
    b4_10babaa_odBoxOk 8
      ⟨2587, 2715, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_117 :
    b4_10babaa_odBoxOk 8
      ⟨2715, 2843, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_118 :
    b4_10babaa_odBoxOk 8
      ⟨5686, 5915, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_119 :
    b4_10babaa_odBoxOk 8
      ⟨5915, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 8
      48 1
      827 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 8
      48 1
      9 1 (b4_10babaa_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_59 <|
  hr
private theorem b4_10babaa_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 8
      48 1
      827 64 b4_10babaa_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od8_119 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10babaa_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 8
      48 1
      9 1 b4_10babaa_od8_boxes = true :=
  b4_10babaa_od8_ok_s0 <|
  b4_10babaa_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
