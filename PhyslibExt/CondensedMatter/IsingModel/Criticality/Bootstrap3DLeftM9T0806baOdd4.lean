/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0806baCore

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.51675]x[1.399,1.3995]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t08_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_06ba_od4_0 :
    m9t08_06ba_odBoxOk 4
      ⟨80, 81, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_1 :
    m9t08_06ba_odBoxOk 4
      ⟨81, 82, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_2 :
    m9t08_06ba_odBoxOk 4
      ⟨82, 83, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_3 :
    m9t08_06ba_odBoxOk 4
      ⟨83, 84, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_4 :
    m9t08_06ba_odBoxOk 4
      ⟨84, 85, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_5 :
    m9t08_06ba_odBoxOk 4
      ⟨85, 86, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_6 :
    m9t08_06ba_odBoxOk 4
      ⟨86, 87, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_7 :
    m9t08_06ba_odBoxOk 4
      ⟨87, 88, 16, 55, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_8 :
    m9t08_06ba_odBoxOk 4
      ⟨176, 177, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_9 :
    m9t08_06ba_odBoxOk 4
      ⟨177, 178, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_10 :
    m9t08_06ba_odBoxOk 4
      ⟨178, 179, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_11 :
    m9t08_06ba_odBoxOk 4
      ⟨179, 180, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_12 :
    m9t08_06ba_odBoxOk 4
      ⟨180, 181, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_13 :
    m9t08_06ba_odBoxOk 4
      ⟨181, 182, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_14 :
    m9t08_06ba_odBoxOk 4
      ⟨182, 183, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_15 :
    m9t08_06ba_odBoxOk 4
      ⟨183, 184, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_16 :
    m9t08_06ba_odBoxOk 4
      ⟨184, 185, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_17 :
    m9t08_06ba_odBoxOk 4
      ⟨185, 186, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_18 :
    m9t08_06ba_odBoxOk 4
      ⟨186, 187, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_19 :
    m9t08_06ba_odBoxOk 4
      ⟨187, 188, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_20 :
    m9t08_06ba_odBoxOk 4
      ⟨188, 189, 32, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_21 :
    m9t08_06ba_odBoxOk 4
      ⟨189, 190, 32, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_22 :
    m9t08_06ba_odBoxOk 4
      ⟨190, 191, 32, 55, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_23 :
    m9t08_06ba_odBoxOk 4
      ⟨382, 383, 64, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_24 :
    m9t08_06ba_odBoxOk 4
      ⟨383, 384, 64, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_25 :
    m9t08_06ba_odBoxOk 4
      ⟨384, 385, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_26 :
    m9t08_06ba_odBoxOk 4
      ⟨385, 386, 64, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_27 :
    m9t08_06ba_odBoxOk 4
      ⟨386, 387, 64, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_28 :
    m9t08_06ba_odBoxOk 4
      ⟨387, 388, 64, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_29 :
    m9t08_06ba_odBoxOk 4
      ⟨388, 389, 64, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_30 :
    m9t08_06ba_odBoxOk 4
      ⟨778, 779, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_31 :
    m9t08_06ba_odBoxOk 4
      ⟨779, 780, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_32 :
    m9t08_06ba_odBoxOk 4
      ⟨780, 781, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_33 :
    m9t08_06ba_odBoxOk 4
      ⟨781, 782, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_34 :
    m9t08_06ba_odBoxOk 4
      ⟨782, 783, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_35 :
    m9t08_06ba_odBoxOk 4
      ⟨783, 784, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_36 :
    m9t08_06ba_odBoxOk 4
      ⟨784, 785, 128, 54, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_37 :
    m9t08_06ba_odBoxOk 4
      ⟨785, 786, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_38 :
    m9t08_06ba_odBoxOk 4
      ⟨786, 787, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_39 :
    m9t08_06ba_odBoxOk 4
      ⟨787, 789, 128, 54, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_40 :
    m9t08_06ba_odBoxOk 4
      ⟨789, 791, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_41 :
    m9t08_06ba_odBoxOk 4
      ⟨791, 793, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_42 :
    m9t08_06ba_odBoxOk 4
      ⟨793, 795, 128, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_43 :
    m9t08_06ba_odBoxOk 4
      ⟨795, 797, 128, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_44 :
    m9t08_06ba_odBoxOk 4
      ⟨797, 799, 128, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_45 :
    m9t08_06ba_odBoxOk 4
      ⟨799, 803, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_46 :
    m9t08_06ba_odBoxOk 4
      ⟨803, 807, 128, 54, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_47 :
    m9t08_06ba_odBoxOk 4
      ⟨807, 811, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_48 :
    m9t08_06ba_odBoxOk 4
      ⟨811, 815, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_49 :
    m9t08_06ba_odBoxOk 4
      ⟨815, 819, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_50 :
    m9t08_06ba_odBoxOk 4
      ⟨819, 823, 128, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_51 :
    m9t08_06ba_odBoxOk 4
      ⟨823, 827, 128, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_52 :
    m9t08_06ba_odBoxOk 4
      ⟨827, 835, 128, 54, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_53 :
    m9t08_06ba_odBoxOk 4
      ⟨835, 843, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_54 :
    m9t08_06ba_odBoxOk 4
      ⟨843, 851, 128, 54, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_55 :
    m9t08_06ba_odBoxOk 4
      ⟨851, 859, 128, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_56 :
    m9t08_06ba_odBoxOk 4
      ⟨859, 867, 128, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_57 :
    m9t08_06ba_odBoxOk 4
      ⟨867, 875, 128, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_58 :
    m9t08_06ba_odBoxOk 4
      ⟨875, 883, 128, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_59 :
    m9t08_06ba_odBoxOk 4
      ⟨883, 891, 128, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_60 :
    m9t08_06ba_odBoxOk 4
      ⟨891, 899, 128, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_61 :
    m9t08_06ba_odBoxOk 4
      ⟨899, 907, 128, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_62 :
    m9t08_06ba_odBoxOk 4
      ⟨907, 915, 128, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_63 :
    m9t08_06ba_odBoxOk 4
      ⟨915, 923, 128, 53, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_64 :
    m9t08_06ba_odBoxOk 4
      ⟨923, 931, 128, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_65 :
    m9t08_06ba_odBoxOk 4
      ⟨931, 939, 128, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_66 :
    m9t08_06ba_odBoxOk 4
      ⟨939, 947, 128, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_67 :
    m9t08_06ba_odBoxOk 4
      ⟨947, 955, 128, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_68 :
    m9t08_06ba_odBoxOk 4
      ⟨955, 971, 128, 53, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_69 :
    m9t08_06ba_odBoxOk 4
      ⟨971, 987, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_70 :
    m9t08_06ba_odBoxOk 4
      ⟨987, 1003, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_71 :
    m9t08_06ba_odBoxOk 4
      ⟨1003, 1019, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_72 :
    m9t08_06ba_odBoxOk 4
      ⟨1019, 1035, 128, 53, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_73 :
    m9t08_06ba_odBoxOk 4
      ⟨1035, 1051, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_74 :
    m9t08_06ba_odBoxOk 4
      ⟨1051, 1067, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_75 :
    m9t08_06ba_odBoxOk 4
      ⟨1067, 1083, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_76 :
    m9t08_06ba_odBoxOk 4
      ⟨1083, 1099, 128, 52, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_77 :
    m9t08_06ba_odBoxOk 4
      ⟨1099, 1115, 128, 52, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_78 :
    m9t08_06ba_odBoxOk 4
      ⟨1115, 1123, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_79 :
    m9t08_06ba_odBoxOk 4
      ⟨1123, 1131, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_80 :
    m9t08_06ba_odBoxOk 4
      ⟨1131, 1139, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_81 :
    m9t08_06ba_odBoxOk 4
      ⟨1139, 1147, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_82 :
    m9t08_06ba_odBoxOk 4
      ⟨1147, 1155, 128, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_83 :
    m9t08_06ba_odBoxOk 4
      ⟨1155, 1163, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_84 :
    m9t08_06ba_odBoxOk 4
      ⟨1163, 1171, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_85 :
    m9t08_06ba_odBoxOk 4
      ⟨1171, 1179, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_86 :
    m9t08_06ba_odBoxOk 4
      ⟨1179, 1187, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_87 :
    m9t08_06ba_odBoxOk 4
      ⟨1187, 1195, 128, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_88 :
    m9t08_06ba_odBoxOk 4
      ⟨1195, 1203, 128, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_89 :
    m9t08_06ba_odBoxOk 4
      ⟨1203, 1211, 128, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_90 :
    m9t08_06ba_odBoxOk 4
      ⟨1211, 1219, 128, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_91 :
    m9t08_06ba_odBoxOk 4
      ⟨1219, 1227, 128, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_92 :
    m9t08_06ba_odBoxOk 4
      ⟨1227, 1235, 128, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_93 :
    m9t08_06ba_odBoxOk 4
      ⟨1235, 1243, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_94 :
    m9t08_06ba_odBoxOk 4
      ⟨1243, 1251, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_95 :
    m9t08_06ba_odBoxOk 4
      ⟨1251, 1259, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_96 :
    m9t08_06ba_odBoxOk 4
      ⟨1259, 1263, 128, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_97 :
    m9t08_06ba_odBoxOk 4
      ⟨1263, 1267, 128, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_98 :
    m9t08_06ba_odBoxOk 4
      ⟨1267, 1271, 128, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_99 :
    m9t08_06ba_odBoxOk 4
      ⟨1271, 1275, 128, 51, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_100 :
    m9t08_06ba_odBoxOk 4
      ⟨1275, 1279, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_101 :
    m9t08_06ba_odBoxOk 4
      ⟨1279, 1283, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_102 :
    m9t08_06ba_odBoxOk 4
      ⟨1283, 1287, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_103 :
    m9t08_06ba_odBoxOk 4
      ⟨1287, 1291, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_104 :
    m9t08_06ba_odBoxOk 4
      ⟨1291, 1295, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_105 :
    m9t08_06ba_odBoxOk 4
      ⟨1295, 1299, 128, 50, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_106 :
    m9t08_06ba_odBoxOk 4
      ⟨1299, 1301, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_107 :
    m9t08_06ba_odBoxOk 4
      ⟨1301, 1303, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_108 :
    m9t08_06ba_odBoxOk 4
      ⟨1303, 1305, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_109 :
    m9t08_06ba_odBoxOk 4
      ⟨1305, 1307, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_110 :
    m9t08_06ba_odBoxOk 4
      ⟨1307, 1309, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_111 :
    m9t08_06ba_odBoxOk 4
      ⟨1309, 1311, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_112 :
    m9t08_06ba_odBoxOk 4
      ⟨1311, 1313, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_113 :
    m9t08_06ba_odBoxOk 4
      ⟨1313, 1315, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_114 :
    m9t08_06ba_odBoxOk 4
      ⟨1315, 1319, 128, 50, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_115 :
    m9t08_06ba_odBoxOk 4
      ⟨1319, 1323, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_116 :
    m9t08_06ba_odBoxOk 4
      ⟨1323, 1327, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_117 :
    m9t08_06ba_odBoxOk 4
      ⟨1327, 1331, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_118 :
    m9t08_06ba_odBoxOk 4
      ⟨1331, 1335, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_119 :
    m9t08_06ba_odBoxOk 4
      ⟨1335, 1339, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_120 :
    m9t08_06ba_odBoxOk 4
      ⟨1339, 1343, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_121 :
    m9t08_06ba_odBoxOk 4
      ⟨1343, 1347, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_122 :
    m9t08_06ba_odBoxOk 4
      ⟨1347, 1351, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_123 :
    m9t08_06ba_odBoxOk 4
      ⟨1351, 1355, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_124 :
    m9t08_06ba_odBoxOk 4
      ⟨1355, 1363, 128, 50, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_125 :
    m9t08_06ba_odBoxOk 4
      ⟨1363, 1371, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_126 :
    m9t08_06ba_odBoxOk 4
      ⟨1371, 1379, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_127 :
    m9t08_06ba_odBoxOk 4
      ⟨1379, 1387, 128, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_128 :
    m9t08_06ba_odBoxOk 4
      ⟨1387, 1395, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_129 :
    m9t08_06ba_odBoxOk 4
      ⟨1395, 1403, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_130 :
    m9t08_06ba_odBoxOk 4
      ⟨1403, 1411, 128, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_131 :
    m9t08_06ba_odBoxOk 4
      ⟨1411, 1419, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_132 :
    m9t08_06ba_odBoxOk 4
      ⟨1419, 1427, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_133 :
    m9t08_06ba_odBoxOk 4
      ⟨1427, 1435, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_134 :
    m9t08_06ba_odBoxOk 4
      ⟨1435, 1451, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_135 :
    m9t08_06ba_odBoxOk 4
      ⟨1451, 1467, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_136 :
    m9t08_06ba_odBoxOk 4
      ⟨1467, 1483, 128, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_137 :
    m9t08_06ba_odBoxOk 4
      ⟨1483, 1499, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_138 :
    m9t08_06ba_odBoxOk 4
      ⟨1499, 1515, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_139 :
    m9t08_06ba_odBoxOk 4
      ⟨1515, 1531, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_140 :
    m9t08_06ba_odBoxOk 4
      ⟨1531, 1547, 128, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_141 :
    m9t08_06ba_odBoxOk 4
      ⟨1547, 1563, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_142 :
    m9t08_06ba_odBoxOk 4
      ⟨1563, 1579, 128, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_143 :
    m9t08_06ba_odBoxOk 4
      ⟨1579, 1595, 128, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_144 :
    m9t08_06ba_odBoxOk 4
      ⟨1595, 1611, 128, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_145 :
    m9t08_06ba_odBoxOk 4
      ⟨1611, 1627, 128, 48, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_146 :
    m9t08_06ba_odBoxOk 4
      ⟨1627, 1659, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_147 :
    m9t08_06ba_odBoxOk 4
      ⟨1659, 1691, 128, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_148 :
    m9t08_06ba_odBoxOk 4
      ⟨1691, 1723, 128, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_149 :
    m9t08_06ba_odBoxOk 4
      ⟨1723, 1755, 128, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_150 :
    m9t08_06ba_odBoxOk 4
      ⟨1755, 1787, 128, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_151 :
    m9t08_06ba_odBoxOk 4
      ⟨1787, 1819, 128, 47, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_152 :
    m9t08_06ba_odBoxOk 4
      ⟨1819, 1851, 128, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_153 :
    m9t08_06ba_odBoxOk 4
      ⟨1851, 1883, 128, 46, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_154 :
    m9t08_06ba_odBoxOk 4
      ⟨1883, 1915, 128, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_155 :
    m9t08_06ba_odBoxOk 4
      ⟨1915, 1947, 128, 46, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_156 :
    m9t08_06ba_odBoxOk 4
      ⟨1947, 1979, 128, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_157 :
    m9t08_06ba_odBoxOk 4
      ⟨1979, 2011, 128, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_158 :
    m9t08_06ba_odBoxOk 4
      ⟨2011, 2043, 128, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_159 :
    m9t08_06ba_odBoxOk 4
      ⟨2043, 2075, 128, 45, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_160 :
    m9t08_06ba_odBoxOk 4
      ⟨2075, 2139, 128, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_161 :
    m9t08_06ba_odBoxOk 4
      ⟨2139, 2203, 128, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_162 :
    m9t08_06ba_odBoxOk 4
      ⟨2203, 2267, 128, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_163 :
    m9t08_06ba_odBoxOk 4
      ⟨2267, 2331, 128, 43, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_164 :
    m9t08_06ba_odBoxOk 4
      ⟨2331, 2395, 128, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_165 :
    m9t08_06ba_odBoxOk 4
      ⟨2395, 2459, 128, 42, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_166 :
    m9t08_06ba_odBoxOk 4
      ⟨2459, 2523, 128, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_167 :
    m9t08_06ba_odBoxOk 4
      ⟨2523, 2587, 128, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_168 :
    m9t08_06ba_odBoxOk 4
      ⟨2587, 2651, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_169 :
    m9t08_06ba_odBoxOk 4
      ⟨2651, 2715, 128, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_170 :
    m9t08_06ba_odBoxOk 4
      ⟨2715, 2779, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_171 :
    m9t08_06ba_odBoxOk 4
      ⟨2779, 2843, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_172 :
    m9t08_06ba_odBoxOk 4
      ⟨2843, 2907, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_173 :
    m9t08_06ba_odBoxOk 4
      ⟨2907, 2971, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_174 :
    m9t08_06ba_odBoxOk 4
      ⟨2971, 3035, 128, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_175 :
    m9t08_06ba_odBoxOk 4
      ⟨3035, 3099, 128, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_176 :
    m9t08_06ba_odBoxOk 4
      ⟨3099, 3227, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_177 :
    m9t08_06ba_odBoxOk 4
      ⟨3227, 3355, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_178 :
    m9t08_06ba_odBoxOk 4
      ⟨3355, 3483, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_179 :
    m9t08_06ba_odBoxOk 4
      ⟨3483, 3611, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_180 :
    m9t08_06ba_odBoxOk 4
      ⟨3611, 3739, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_181 :
    m9t08_06ba_odBoxOk 4
      ⟨3739, 3867, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_182 :
    m9t08_06ba_odBoxOk 4
      ⟨3867, 3995, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_183 :
    m9t08_06ba_odBoxOk 4
      ⟨3995, 4123, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_184 :
    m9t08_06ba_odBoxOk 4
      ⟨4123, 4251, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_185 :
    m9t08_06ba_odBoxOk 4
      ⟨4251, 4379, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_186 :
    m9t08_06ba_odBoxOk 4
      ⟨4379, 4507, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_187 :
    m9t08_06ba_odBoxOk 4
      ⟨4507, 4635, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_188 :
    m9t08_06ba_odBoxOk 4
      ⟨4635, 4763, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_189 :
    m9t08_06ba_odBoxOk 4
      ⟨4763, 4891, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_190 :
    m9t08_06ba_odBoxOk 4
      ⟨4891, 5019, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_191 :
    m9t08_06ba_odBoxOk 4
      ⟨5019, 5147, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_192 :
    m9t08_06ba_odBoxOk 4
      ⟨5147, 5275, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_193 :
    m9t08_06ba_odBoxOk 4
      ⟨5275, 5403, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_194 :
    m9t08_06ba_odBoxOk 4
      ⟨5403, 5659, 128, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_195 :
    m9t08_06ba_odBoxOk 4
      ⟨5659, 5915, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_196 :
    m9t08_06ba_odBoxOk 4
      ⟨5915, 6171, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_197 :
    m9t08_06ba_odBoxOk 4
      ⟨6171, 6427, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_198 :
    m9t08_06ba_odBoxOk 4
      ⟨6427, 6683, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_199 :
    m9t08_06ba_odBoxOk 4
      ⟨6683, 6939, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_200 :
    m9t08_06ba_odBoxOk 4
      ⟨6939, 7195, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_201 :
    m9t08_06ba_odBoxOk 4
      ⟨14390, 14875, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_202 :
    m9t08_06ba_odBoxOk 4
      ⟨14875, 15360, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06ba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 4
      60 1
      891 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 4
      60 1
      5 1 (m9t08_06ba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_59 <|
  hr
private theorem m9t08_06ba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 4
      60 1
      1339 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 4
      60 1
      891 128 (m9t08_06ba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_119 <|
  hr
private theorem m9t08_06ba_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 4
      60 1
      3611 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 4
      60 1
      1339 128 (m9t08_06ba_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_179 <|
  hr
private theorem m9t08_06ba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 4
      60 1
      3611 128 m9t08_06ba_od4_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06ba_od4_202 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_06ba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06ba_pPos m9t08_06ba_pNeg m9t08_06ba_pPosCol m9t08_06ba_pNegCol
      2066 2067 5596 5598 4000 4
      60 1
      5 1 m9t08_06ba_od4_boxes = true :=
  m9t08_06ba_od4_ok_s0 <|
  m9t08_06ba_od4_ok_s1 <|
  m9t08_06ba_od4_ok_s2 <|
  m9t08_06ba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
