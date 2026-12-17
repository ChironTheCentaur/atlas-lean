/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B31bbbbCore

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.517]x[1.359375,1.36]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m8b_31bbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_31bbbb_od4_0 :
    m8b_31bbbb_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_1 :
    m8b_31bbbb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_2 :
    m8b_31bbbb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_3 :
    m8b_31bbbb_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_4 :
    m8b_31bbbb_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_5 :
    m8b_31bbbb_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_6 :
    m8b_31bbbb_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_7 :
    m8b_31bbbb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_8 :
    m8b_31bbbb_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_9 :
    m8b_31bbbb_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_10 :
    m8b_31bbbb_odBoxOk 4
      ⟨90, 91, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_11 :
    m8b_31bbbb_odBoxOk 4
      ⟨182, 183, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_12 :
    m8b_31bbbb_odBoxOk 4
      ⟨183, 184, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_13 :
    m8b_31bbbb_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_14 :
    m8b_31bbbb_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_15 :
    m8b_31bbbb_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_16 :
    m8b_31bbbb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_17 :
    m8b_31bbbb_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_18 :
    m8b_31bbbb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_19 :
    m8b_31bbbb_odBoxOk 4
      ⟨190, 191, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_20 :
    m8b_31bbbb_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_21 :
    m8b_31bbbb_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_22 :
    m8b_31bbbb_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_23 :
    m8b_31bbbb_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_24 :
    m8b_31bbbb_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_25 :
    m8b_31bbbb_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_26 :
    m8b_31bbbb_odBoxOk 4
      ⟨776, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_27 :
    m8b_31bbbb_odBoxOk 4
      ⟨777, 778, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_28 :
    m8b_31bbbb_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_29 :
    m8b_31bbbb_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_30 :
    m8b_31bbbb_odBoxOk 4
      ⟨780, 781, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_31 :
    m8b_31bbbb_odBoxOk 4
      ⟨1562, 1563, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_32 :
    m8b_31bbbb_odBoxOk 4
      ⟨1563, 1564, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_33 :
    m8b_31bbbb_odBoxOk 4
      ⟨1564, 1565, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_34 :
    m8b_31bbbb_odBoxOk 4
      ⟨1565, 1566, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_35 :
    m8b_31bbbb_odBoxOk 4
      ⟨1566, 1567, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_36 :
    m8b_31bbbb_odBoxOk 4
      ⟨1567, 1568, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_37 :
    m8b_31bbbb_odBoxOk 4
      ⟨784, 785, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_38 :
    m8b_31bbbb_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_39 :
    m8b_31bbbb_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_40 :
    m8b_31bbbb_odBoxOk 4
      ⟨787, 788, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_41 :
    m8b_31bbbb_odBoxOk 4
      ⟨788, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_42 :
    m8b_31bbbb_odBoxOk 4
      ⟨789, 791, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_43 :
    m8b_31bbbb_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_44 :
    m8b_31bbbb_odBoxOk 4
      ⟨793, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_45 :
    m8b_31bbbb_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_46 :
    m8b_31bbbb_odBoxOk 4
      ⟨797, 799, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_47 :
    m8b_31bbbb_odBoxOk 4
      ⟨799, 801, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_48 :
    m8b_31bbbb_odBoxOk 4
      ⟨801, 803, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_49 :
    m8b_31bbbb_odBoxOk 4
      ⟨803, 807, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_50 :
    m8b_31bbbb_odBoxOk 4
      ⟨807, 811, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_51 :
    m8b_31bbbb_odBoxOk 4
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_52 :
    m8b_31bbbb_odBoxOk 4
      ⟨815, 819, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_53 :
    m8b_31bbbb_odBoxOk 4
      ⟨819, 823, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_54 :
    m8b_31bbbb_odBoxOk 4
      ⟨823, 827, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_55 :
    m8b_31bbbb_odBoxOk 4
      ⟨827, 831, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_56 :
    m8b_31bbbb_odBoxOk 4
      ⟨831, 835, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_57 :
    m8b_31bbbb_odBoxOk 4
      ⟨835, 839, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_58 :
    m8b_31bbbb_odBoxOk 4
      ⟨839, 843, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_59 :
    m8b_31bbbb_odBoxOk 4
      ⟨843, 851, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_60 :
    m8b_31bbbb_odBoxOk 4
      ⟨851, 859, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_61 :
    m8b_31bbbb_odBoxOk 4
      ⟨859, 867, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_62 :
    m8b_31bbbb_odBoxOk 4
      ⟨867, 875, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_63 :
    m8b_31bbbb_odBoxOk 4
      ⟨875, 883, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_64 :
    m8b_31bbbb_odBoxOk 4
      ⟨883, 891, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_65 :
    m8b_31bbbb_odBoxOk 4
      ⟨891, 899, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_66 :
    m8b_31bbbb_odBoxOk 4
      ⟨899, 907, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_67 :
    m8b_31bbbb_odBoxOk 4
      ⟨907, 915, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_68 :
    m8b_31bbbb_odBoxOk 4
      ⟨915, 923, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_69 :
    m8b_31bbbb_odBoxOk 4
      ⟨923, 931, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_70 :
    m8b_31bbbb_odBoxOk 4
      ⟨931, 939, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_71 :
    m8b_31bbbb_odBoxOk 4
      ⟨939, 947, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_72 :
    m8b_31bbbb_odBoxOk 4
      ⟨947, 955, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_73 :
    m8b_31bbbb_odBoxOk 4
      ⟨955, 963, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_74 :
    m8b_31bbbb_odBoxOk 4
      ⟨963, 971, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_75 :
    m8b_31bbbb_odBoxOk 4
      ⟨971, 979, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_76 :
    m8b_31bbbb_odBoxOk 4
      ⟨979, 987, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_77 :
    m8b_31bbbb_odBoxOk 4
      ⟨987, 995, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_78 :
    m8b_31bbbb_odBoxOk 4
      ⟨995, 1003, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_79 :
    m8b_31bbbb_odBoxOk 4
      ⟨1003, 1011, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_80 :
    m8b_31bbbb_odBoxOk 4
      ⟨1011, 1019, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_81 :
    m8b_31bbbb_odBoxOk 4
      ⟨1019, 1035, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_82 :
    m8b_31bbbb_odBoxOk 4
      ⟨1035, 1051, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_83 :
    m8b_31bbbb_odBoxOk 4
      ⟨1051, 1067, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_84 :
    m8b_31bbbb_odBoxOk 4
      ⟨1067, 1083, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_85 :
    m8b_31bbbb_odBoxOk 4
      ⟨1083, 1099, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_86 :
    m8b_31bbbb_odBoxOk 4
      ⟨1099, 1115, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_87 :
    m8b_31bbbb_odBoxOk 4
      ⟨1115, 1131, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_88 :
    m8b_31bbbb_odBoxOk 4
      ⟨1131, 1147, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_89 :
    m8b_31bbbb_odBoxOk 4
      ⟨1147, 1163, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_90 :
    m8b_31bbbb_odBoxOk 4
      ⟨1163, 1179, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_91 :
    m8b_31bbbb_odBoxOk 4
      ⟨1179, 1195, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_92 :
    m8b_31bbbb_odBoxOk 4
      ⟨1195, 1211, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_93 :
    m8b_31bbbb_odBoxOk 4
      ⟨1211, 1227, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_94 :
    m8b_31bbbb_odBoxOk 4
      ⟨1227, 1243, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_95 :
    m8b_31bbbb_odBoxOk 4
      ⟨1243, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_96 :
    m8b_31bbbb_odBoxOk 4
      ⟨1259, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_97 :
    m8b_31bbbb_odBoxOk 4
      ⟨1275, 1291, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_98 :
    m8b_31bbbb_odBoxOk 4
      ⟨1291, 1307, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_99 :
    m8b_31bbbb_odBoxOk 4
      ⟨1307, 1323, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_100 :
    m8b_31bbbb_odBoxOk 4
      ⟨1323, 1339, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_101 :
    m8b_31bbbb_odBoxOk 4
      ⟨1339, 1355, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_102 :
    m8b_31bbbb_odBoxOk 4
      ⟨1355, 1371, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_103 :
    m8b_31bbbb_odBoxOk 4
      ⟨1371, 1387, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_104 :
    m8b_31bbbb_odBoxOk 4
      ⟨1387, 1403, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_105 :
    m8b_31bbbb_odBoxOk 4
      ⟨1403, 1419, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_106 :
    m8b_31bbbb_odBoxOk 4
      ⟨1419, 1435, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_107 :
    m8b_31bbbb_odBoxOk 4
      ⟨1435, 1451, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_108 :
    m8b_31bbbb_odBoxOk 4
      ⟨1451, 1467, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_109 :
    m8b_31bbbb_odBoxOk 4
      ⟨1467, 1483, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_110 :
    m8b_31bbbb_odBoxOk 4
      ⟨1483, 1499, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_111 :
    m8b_31bbbb_odBoxOk 4
      ⟨1499, 1515, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_112 :
    m8b_31bbbb_odBoxOk 4
      ⟨1515, 1531, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_113 :
    m8b_31bbbb_odBoxOk 4
      ⟨1531, 1547, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_114 :
    m8b_31bbbb_odBoxOk 4
      ⟨1547, 1563, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_115 :
    m8b_31bbbb_odBoxOk 4
      ⟨1563, 1579, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_116 :
    m8b_31bbbb_odBoxOk 4
      ⟨1579, 1595, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_117 :
    m8b_31bbbb_odBoxOk 4
      ⟨1595, 1611, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_118 :
    m8b_31bbbb_odBoxOk 4
      ⟨1611, 1643, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_119 :
    m8b_31bbbb_odBoxOk 4
      ⟨1643, 1675, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_120 :
    m8b_31bbbb_odBoxOk 4
      ⟨1675, 1707, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_121 :
    m8b_31bbbb_odBoxOk 4
      ⟨1707, 1739, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_122 :
    m8b_31bbbb_odBoxOk 4
      ⟨1739, 1771, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_123 :
    m8b_31bbbb_odBoxOk 4
      ⟨1771, 1803, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_124 :
    m8b_31bbbb_odBoxOk 4
      ⟨1803, 1835, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_125 :
    m8b_31bbbb_odBoxOk 4
      ⟨1835, 1867, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_126 :
    m8b_31bbbb_odBoxOk 4
      ⟨1867, 1899, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_127 :
    m8b_31bbbb_odBoxOk 4
      ⟨1899, 1931, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_128 :
    m8b_31bbbb_odBoxOk 4
      ⟨1931, 1963, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_129 :
    m8b_31bbbb_odBoxOk 4
      ⟨1963, 1995, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_130 :
    m8b_31bbbb_odBoxOk 4
      ⟨1995, 2027, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_131 :
    m8b_31bbbb_odBoxOk 4
      ⟨2027, 2059, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_132 :
    m8b_31bbbb_odBoxOk 4
      ⟨2059, 2091, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_133 :
    m8b_31bbbb_odBoxOk 4
      ⟨2091, 2123, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_134 :
    m8b_31bbbb_odBoxOk 4
      ⟨2123, 2155, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_135 :
    m8b_31bbbb_odBoxOk 4
      ⟨2155, 2219, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_136 :
    m8b_31bbbb_odBoxOk 4
      ⟨2219, 2283, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_137 :
    m8b_31bbbb_odBoxOk 4
      ⟨2283, 2347, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_138 :
    m8b_31bbbb_odBoxOk 4
      ⟨2347, 2411, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_139 :
    m8b_31bbbb_odBoxOk 4
      ⟨2411, 2475, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_140 :
    m8b_31bbbb_odBoxOk 4
      ⟨2475, 2539, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_141 :
    m8b_31bbbb_odBoxOk 4
      ⟨2539, 2603, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_142 :
    m8b_31bbbb_odBoxOk 4
      ⟨2603, 2667, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_143 :
    m8b_31bbbb_odBoxOk 4
      ⟨2667, 2731, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_144 :
    m8b_31bbbb_odBoxOk 4
      ⟨2731, 2795, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_145 :
    m8b_31bbbb_odBoxOk 4
      ⟨2795, 2859, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_146 :
    m8b_31bbbb_odBoxOk 4
      ⟨2859, 2923, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_147 :
    m8b_31bbbb_odBoxOk 4
      ⟨2923, 2987, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_148 :
    m8b_31bbbb_odBoxOk 4
      ⟨2987, 3051, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_149 :
    m8b_31bbbb_odBoxOk 4
      ⟨3051, 3115, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_150 :
    m8b_31bbbb_odBoxOk 4
      ⟨3115, 3243, 128, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_151 :
    m8b_31bbbb_odBoxOk 4
      ⟨3243, 3371, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_152 :
    m8b_31bbbb_odBoxOk 4
      ⟨3371, 3499, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_153 :
    m8b_31bbbb_odBoxOk 4
      ⟨3499, 3627, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_154 :
    m8b_31bbbb_odBoxOk 4
      ⟨3627, 3755, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_155 :
    m8b_31bbbb_odBoxOk 4
      ⟨3755, 3883, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_156 :
    m8b_31bbbb_odBoxOk 4
      ⟨3883, 4011, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_157 :
    m8b_31bbbb_odBoxOk 4
      ⟨4011, 4139, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_158 :
    m8b_31bbbb_odBoxOk 4
      ⟨4139, 4267, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_159 :
    m8b_31bbbb_odBoxOk 4
      ⟨4267, 4395, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_160 :
    m8b_31bbbb_odBoxOk 4
      ⟨4395, 4523, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_161 :
    m8b_31bbbb_odBoxOk 4
      ⟨4523, 4651, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_162 :
    m8b_31bbbb_odBoxOk 4
      ⟨4651, 4779, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_163 :
    m8b_31bbbb_odBoxOk 4
      ⟨4779, 4907, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_164 :
    m8b_31bbbb_odBoxOk 4
      ⟨4907, 5035, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_165 :
    m8b_31bbbb_odBoxOk 4
      ⟨5035, 5291, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_166 :
    m8b_31bbbb_odBoxOk 4
      ⟨5291, 5547, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_167 :
    m8b_31bbbb_odBoxOk 4
      ⟨5547, 5803, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_168 :
    m8b_31bbbb_odBoxOk 4
      ⟨11606, 11947, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_169 :
    m8b_31bbbb_odBoxOk 4
      ⟨11947, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbbb_pPos m8b_31bbbb_pNeg m8b_31bbbb_pPosCol m8b_31bbbb_pNegCol
      4132 4136 10875 10880 8000 4
      48 1
      851 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbbb_pPos m8b_31bbbb_pNeg m8b_31bbbb_pPosCol m8b_31bbbb_pNegCol
      4132 4136 10875 10880 8000 4
      48 1
      5 1 (m8b_31bbbb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_59 <|
  hr
private theorem m8b_31bbbb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbbb_pPos m8b_31bbbb_pNeg m8b_31bbbb_pPosCol m8b_31bbbb_pNegCol
      4132 4136 10875 10880 8000 4
      48 1
      1675 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbbb_pPos m8b_31bbbb_pNeg m8b_31bbbb_pPosCol m8b_31bbbb_pNegCol
      4132 4136 10875 10880 8000 4
      48 1
      851 128 (m8b_31bbbb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_119 <|
  hr
private theorem m8b_31bbbb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbbb_pPos m8b_31bbbb_pNeg m8b_31bbbb_pPosCol m8b_31bbbb_pNegCol
      4132 4136 10875 10880 8000 4
      48 1
      1675 128 m8b_31bbbb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od4_169 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_31bbbb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbbb_pPos m8b_31bbbb_pNeg m8b_31bbbb_pPosCol m8b_31bbbb_pNegCol
      4132 4136 10875 10880 8000 4
      48 1
      5 1 m8b_31bbbb_od4_boxes = true :=
  m8b_31bbbb_od4_ok_s0 <|
  m8b_31bbbb_od4_ok_s1 <|
  m8b_31bbbb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
