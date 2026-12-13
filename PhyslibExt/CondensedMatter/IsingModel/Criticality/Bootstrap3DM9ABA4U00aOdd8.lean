/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9ABA4U00aCore

/-!
# Mixed Odd Chunk 8 for `[0.516,0.5165]x[1.3735,1.374062]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9aba4u_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba4u_00a_od8_0 :
    m9aba4u_00a_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_1 :
    m9aba4u_00a_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_2 :
    m9aba4u_00a_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_3 :
    m9aba4u_00a_odBoxOk 8
      ⟨75, 76, 8, 39, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_4 :
    m9aba4u_00a_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_5 :
    m9aba4u_00a_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_6 :
    m9aba4u_00a_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_7 :
    m9aba4u_00a_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_8 :
    m9aba4u_00a_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_9 :
    m9aba4u_00a_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_10 :
    m9aba4u_00a_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_11 :
    m9aba4u_00a_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_12 :
    m9aba4u_00a_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_13 :
    m9aba4u_00a_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_14 :
    m9aba4u_00a_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_15 :
    m9aba4u_00a_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_16 :
    m9aba4u_00a_odBoxOk 8
      ⟨322, 323, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_17 :
    m9aba4u_00a_odBoxOk 8
      ⟨646, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_18 :
    m9aba4u_00a_odBoxOk 8
      ⟨647, 648, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_19 :
    m9aba4u_00a_odBoxOk 8
      ⟨648, 649, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_20 :
    m9aba4u_00a_odBoxOk 8
      ⟨649, 650, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_21 :
    m9aba4u_00a_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_22 :
    m9aba4u_00a_odBoxOk 8
      ⟨651, 652, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_23 :
    m9aba4u_00a_odBoxOk 8
      ⟨652, 653, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_24 :
    m9aba4u_00a_odBoxOk 8
      ⟨653, 654, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_25 :
    m9aba4u_00a_odBoxOk 8
      ⟨654, 655, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_26 :
    m9aba4u_00a_odBoxOk 8
      ⟨655, 656, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_27 :
    m9aba4u_00a_odBoxOk 8
      ⟨656, 657, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_28 :
    m9aba4u_00a_odBoxOk 8
      ⟨657, 659, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_29 :
    m9aba4u_00a_odBoxOk 8
      ⟨659, 661, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_30 :
    m9aba4u_00a_odBoxOk 8
      ⟨661, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_31 :
    m9aba4u_00a_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_32 :
    m9aba4u_00a_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_33 :
    m9aba4u_00a_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_34 :
    m9aba4u_00a_odBoxOk 8
      ⟨669, 671, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_35 :
    m9aba4u_00a_odBoxOk 8
      ⟨671, 675, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_36 :
    m9aba4u_00a_odBoxOk 8
      ⟨675, 679, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_37 :
    m9aba4u_00a_odBoxOk 8
      ⟨679, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_38 :
    m9aba4u_00a_odBoxOk 8
      ⟨683, 687, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_39 :
    m9aba4u_00a_odBoxOk 8
      ⟨687, 691, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_40 :
    m9aba4u_00a_odBoxOk 8
      ⟨691, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_41 :
    m9aba4u_00a_odBoxOk 8
      ⟨695, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_42 :
    m9aba4u_00a_odBoxOk 8
      ⟨699, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_43 :
    m9aba4u_00a_odBoxOk 8
      ⟨703, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_44 :
    m9aba4u_00a_odBoxOk 8
      ⟨707, 711, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_45 :
    m9aba4u_00a_odBoxOk 8
      ⟨711, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_46 :
    m9aba4u_00a_odBoxOk 8
      ⟨715, 723, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_47 :
    m9aba4u_00a_odBoxOk 8
      ⟨723, 731, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_48 :
    m9aba4u_00a_odBoxOk 8
      ⟨731, 739, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_49 :
    m9aba4u_00a_odBoxOk 8
      ⟨739, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_50 :
    m9aba4u_00a_odBoxOk 8
      ⟨747, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_51 :
    m9aba4u_00a_odBoxOk 8
      ⟨755, 763, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_52 :
    m9aba4u_00a_odBoxOk 8
      ⟨763, 771, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_53 :
    m9aba4u_00a_odBoxOk 8
      ⟨771, 779, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_54 :
    m9aba4u_00a_odBoxOk 8
      ⟨779, 787, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_55 :
    m9aba4u_00a_odBoxOk 8
      ⟨787, 795, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_56 :
    m9aba4u_00a_odBoxOk 8
      ⟨795, 803, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_57 :
    m9aba4u_00a_odBoxOk 8
      ⟨803, 811, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_58 :
    m9aba4u_00a_odBoxOk 8
      ⟨811, 819, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_59 :
    m9aba4u_00a_odBoxOk 8
      ⟨819, 827, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_60 :
    m9aba4u_00a_odBoxOk 8
      ⟨827, 835, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_61 :
    m9aba4u_00a_odBoxOk 8
      ⟨835, 843, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_62 :
    m9aba4u_00a_odBoxOk 8
      ⟨843, 851, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_63 :
    m9aba4u_00a_odBoxOk 8
      ⟨851, 859, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_64 :
    m9aba4u_00a_odBoxOk 8
      ⟨859, 875, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_65 :
    m9aba4u_00a_odBoxOk 8
      ⟨875, 891, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_66 :
    m9aba4u_00a_odBoxOk 8
      ⟨891, 907, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_67 :
    m9aba4u_00a_odBoxOk 8
      ⟨907, 923, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_68 :
    m9aba4u_00a_odBoxOk 8
      ⟨923, 939, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_69 :
    m9aba4u_00a_odBoxOk 8
      ⟨939, 955, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_70 :
    m9aba4u_00a_odBoxOk 8
      ⟨955, 971, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_71 :
    m9aba4u_00a_odBoxOk 8
      ⟨971, 987, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_72 :
    m9aba4u_00a_odBoxOk 8
      ⟨987, 1003, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_73 :
    m9aba4u_00a_odBoxOk 8
      ⟨1003, 1019, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_74 :
    m9aba4u_00a_odBoxOk 8
      ⟨1019, 1035, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_75 :
    m9aba4u_00a_odBoxOk 8
      ⟨1035, 1051, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_76 :
    m9aba4u_00a_odBoxOk 8
      ⟨1051, 1067, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_77 :
    m9aba4u_00a_odBoxOk 8
      ⟨1067, 1083, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_78 :
    m9aba4u_00a_odBoxOk 8
      ⟨1083, 1099, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_79 :
    m9aba4u_00a_odBoxOk 8
      ⟨1099, 1115, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_80 :
    m9aba4u_00a_odBoxOk 8
      ⟨1115, 1131, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_81 :
    m9aba4u_00a_odBoxOk 8
      ⟨1131, 1163, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_82 :
    m9aba4u_00a_odBoxOk 8
      ⟨1163, 1195, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_83 :
    m9aba4u_00a_odBoxOk 8
      ⟨1195, 1227, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_84 :
    m9aba4u_00a_odBoxOk 8
      ⟨1227, 1259, 64, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_85 :
    m9aba4u_00a_odBoxOk 8
      ⟨1259, 1291, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_86 :
    m9aba4u_00a_odBoxOk 8
      ⟨1291, 1323, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_87 :
    m9aba4u_00a_odBoxOk 8
      ⟨1323, 1355, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_88 :
    m9aba4u_00a_odBoxOk 8
      ⟨1355, 1387, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_89 :
    m9aba4u_00a_odBoxOk 8
      ⟨1387, 1419, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_90 :
    m9aba4u_00a_odBoxOk 8
      ⟨1419, 1451, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_91 :
    m9aba4u_00a_odBoxOk 8
      ⟨1451, 1483, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_92 :
    m9aba4u_00a_odBoxOk 8
      ⟨1483, 1515, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_93 :
    m9aba4u_00a_odBoxOk 8
      ⟨1515, 1547, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_94 :
    m9aba4u_00a_odBoxOk 8
      ⟨1547, 1579, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_95 :
    m9aba4u_00a_odBoxOk 8
      ⟨1579, 1611, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_96 :
    m9aba4u_00a_odBoxOk 8
      ⟨1611, 1643, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_97 :
    m9aba4u_00a_odBoxOk 8
      ⟨1643, 1707, 64, 23, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_98 :
    m9aba4u_00a_odBoxOk 8
      ⟨1707, 1771, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_99 :
    m9aba4u_00a_odBoxOk 8
      ⟨1771, 1835, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_100 :
    m9aba4u_00a_odBoxOk 8
      ⟨1835, 1899, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_101 :
    m9aba4u_00a_odBoxOk 8
      ⟨1899, 1963, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_102 :
    m9aba4u_00a_odBoxOk 8
      ⟨1963, 2027, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_103 :
    m9aba4u_00a_odBoxOk 8
      ⟨2027, 2091, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_104 :
    m9aba4u_00a_odBoxOk 8
      ⟨2091, 2155, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_105 :
    m9aba4u_00a_odBoxOk 8
      ⟨2155, 2219, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_106 :
    m9aba4u_00a_odBoxOk 8
      ⟨2219, 2283, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_107 :
    m9aba4u_00a_odBoxOk 8
      ⟨2283, 2347, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_108 :
    m9aba4u_00a_odBoxOk 8
      ⟨2347, 2411, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_109 :
    m9aba4u_00a_odBoxOk 8
      ⟨2411, 2475, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_110 :
    m9aba4u_00a_odBoxOk 8
      ⟨2475, 2539, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_111 :
    m9aba4u_00a_odBoxOk 8
      ⟨2539, 2603, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_112 :
    m9aba4u_00a_odBoxOk 8
      ⟨2603, 2667, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_113 :
    m9aba4u_00a_odBoxOk 8
      ⟨2667, 2795, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_114 :
    m9aba4u_00a_odBoxOk 8
      ⟨2795, 2923, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_115 :
    m9aba4u_00a_odBoxOk 8
      ⟨5846, 5995, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_116 :
    m9aba4u_00a_odBoxOk 8
      ⟨5995, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba4u_00a_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00a_pPos m9aba4u_00a_pNeg m9aba4u_00a_pPosCol m9aba4u_00a_pNegCol
      8256 8264 21976 21985 16000 8
      48 1
      827 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00a_pPos m9aba4u_00a_pNeg m9aba4u_00a_pPosCol m9aba4u_00a_pNegCol
      8256 8264 21976 21985 16000 8
      48 1
      9 1 (m9aba4u_00a_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_59 <|
  hr
private theorem m9aba4u_00a_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00a_pPos m9aba4u_00a_pNeg m9aba4u_00a_pPosCol m9aba4u_00a_pNegCol
      8256 8264 21976 21985 16000 8
      48 1
      827 64 m9aba4u_00a_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba4u_00a_od8_116 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aba4u_00a_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba4u_00a_pPos m9aba4u_00a_pNeg m9aba4u_00a_pPosCol m9aba4u_00a_pNegCol
      8256 8264 21976 21985 16000 8
      48 1
      9 1 m9aba4u_00a_od8_boxes = true :=
  m9aba4u_00a_od8_ok_s0 <|
  m9aba4u_00a_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
