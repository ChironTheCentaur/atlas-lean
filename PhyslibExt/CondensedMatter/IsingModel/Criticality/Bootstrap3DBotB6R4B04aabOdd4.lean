/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B04aabCore

/-!
# Mixed Odd Chunk 4 for `[0.5177,0.517787]x[1.3995,1.3996]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6r4b_04aab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4b_04aab_od4_0 :
    b6r4b_04aab_odBoxOk 4
      ⟨160, 161, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_1 :
    b6r4b_04aab_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_2 :
    b6r4b_04aab_odBoxOk 4
      ⟨163, 165, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_3 :
    b6r4b_04aab_odBoxOk 4
      ⟨165, 169, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_4 :
    b6r4b_04aab_odBoxOk 4
      ⟨169, 173, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_5 :
    b6r4b_04aab_odBoxOk 4
      ⟨173, 177, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_6 :
    b6r4b_04aab_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_7 :
    b6r4b_04aab_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_8 :
    b6r4b_04aab_odBoxOk 4
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_9 :
    b6r4b_04aab_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_10 :
    b6r4b_04aab_odBoxOk 4
      ⟨185, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_11 :
    b6r4b_04aab_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_12 :
    b6r4b_04aab_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_13 :
    b6r4b_04aab_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_14 :
    b6r4b_04aab_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_15 :
    b6r4b_04aab_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_16 :
    b6r4b_04aab_odBoxOk 4
      ⟨192, 193, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_17 :
    b6r4b_04aab_odBoxOk 4
      ⟨193, 194, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_18 :
    b6r4b_04aab_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_19 :
    b6r4b_04aab_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_20 :
    b6r4b_04aab_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_21 :
    b6r4b_04aab_odBoxOk 4
      ⟨391, 392, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_22 :
    b6r4b_04aab_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_23 :
    b6r4b_04aab_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_24 :
    b6r4b_04aab_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_25 :
    b6r4b_04aab_odBoxOk 4
      ⟨787, 789, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_26 :
    b6r4b_04aab_odBoxOk 4
      ⟨789, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_27 :
    b6r4b_04aab_odBoxOk 4
      ⟨791, 793, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_28 :
    b6r4b_04aab_odBoxOk 4
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_29 :
    b6r4b_04aab_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_30 :
    b6r4b_04aab_odBoxOk 4
      ⟨797, 801, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_31 :
    b6r4b_04aab_odBoxOk 4
      ⟨801, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_32 :
    b6r4b_04aab_odBoxOk 4
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_33 :
    b6r4b_04aab_odBoxOk 4
      ⟨809, 813, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_34 :
    b6r4b_04aab_odBoxOk 4
      ⟨813, 817, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_35 :
    b6r4b_04aab_odBoxOk 4
      ⟨817, 825, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_36 :
    b6r4b_04aab_odBoxOk 4
      ⟨825, 833, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_37 :
    b6r4b_04aab_odBoxOk 4
      ⟨833, 841, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_38 :
    b6r4b_04aab_odBoxOk 4
      ⟨841, 849, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_39 :
    b6r4b_04aab_odBoxOk 4
      ⟨849, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_40 :
    b6r4b_04aab_odBoxOk 4
      ⟨857, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_41 :
    b6r4b_04aab_odBoxOk 4
      ⟨865, 873, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_42 :
    b6r4b_04aab_odBoxOk 4
      ⟨873, 889, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_43 :
    b6r4b_04aab_odBoxOk 4
      ⟨889, 905, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_44 :
    b6r4b_04aab_odBoxOk 4
      ⟨905, 921, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_45 :
    b6r4b_04aab_odBoxOk 4
      ⟨921, 937, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_46 :
    b6r4b_04aab_odBoxOk 4
      ⟨937, 953, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_47 :
    b6r4b_04aab_odBoxOk 4
      ⟨953, 969, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_48 :
    b6r4b_04aab_odBoxOk 4
      ⟨969, 985, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_49 :
    b6r4b_04aab_odBoxOk 4
      ⟨985, 1001, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_50 :
    b6r4b_04aab_odBoxOk 4
      ⟨1001, 1017, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_51 :
    b6r4b_04aab_odBoxOk 4
      ⟨1017, 1033, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_52 :
    b6r4b_04aab_odBoxOk 4
      ⟨1033, 1049, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_53 :
    b6r4b_04aab_odBoxOk 4
      ⟨1049, 1065, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_54 :
    b6r4b_04aab_odBoxOk 4
      ⟨1065, 1081, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_55 :
    b6r4b_04aab_odBoxOk 4
      ⟨1081, 1097, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_56 :
    b6r4b_04aab_odBoxOk 4
      ⟨1097, 1113, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_57 :
    b6r4b_04aab_odBoxOk 4
      ⟨1113, 1129, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_58 :
    b6r4b_04aab_odBoxOk 4
      ⟨1129, 1145, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_59 :
    b6r4b_04aab_odBoxOk 4
      ⟨1145, 1161, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_60 :
    b6r4b_04aab_odBoxOk 4
      ⟨1161, 1177, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_61 :
    b6r4b_04aab_odBoxOk 4
      ⟨1177, 1193, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_62 :
    b6r4b_04aab_odBoxOk 4
      ⟨1193, 1209, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_63 :
    b6r4b_04aab_odBoxOk 4
      ⟨1209, 1225, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_64 :
    b6r4b_04aab_odBoxOk 4
      ⟨1225, 1241, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_65 :
    b6r4b_04aab_odBoxOk 4
      ⟨1241, 1257, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_66 :
    b6r4b_04aab_odBoxOk 4
      ⟨1257, 1273, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_67 :
    b6r4b_04aab_odBoxOk 4
      ⟨1273, 1289, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_68 :
    b6r4b_04aab_odBoxOk 4
      ⟨1289, 1297, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_69 :
    b6r4b_04aab_odBoxOk 4
      ⟨1297, 1305, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_70 :
    b6r4b_04aab_odBoxOk 4
      ⟨1305, 1313, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_71 :
    b6r4b_04aab_odBoxOk 4
      ⟨1313, 1321, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_72 :
    b6r4b_04aab_odBoxOk 4
      ⟨1321, 1329, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_73 :
    b6r4b_04aab_odBoxOk 4
      ⟨1329, 1337, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_74 :
    b6r4b_04aab_odBoxOk 4
      ⟨1337, 1345, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_75 :
    b6r4b_04aab_odBoxOk 4
      ⟨1345, 1353, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_76 :
    b6r4b_04aab_odBoxOk 4
      ⟨1353, 1361, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_77 :
    b6r4b_04aab_odBoxOk 4
      ⟨1361, 1369, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_78 :
    b6r4b_04aab_odBoxOk 4
      ⟨1369, 1377, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_79 :
    b6r4b_04aab_odBoxOk 4
      ⟨1377, 1385, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_80 :
    b6r4b_04aab_odBoxOk 4
      ⟨1385, 1393, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_81 :
    b6r4b_04aab_odBoxOk 4
      ⟨1393, 1401, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_82 :
    b6r4b_04aab_odBoxOk 4
      ⟨1401, 1409, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_83 :
    b6r4b_04aab_odBoxOk 4
      ⟨1409, 1417, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_84 :
    b6r4b_04aab_odBoxOk 4
      ⟨1417, 1425, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_85 :
    b6r4b_04aab_odBoxOk 4
      ⟨1425, 1433, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_86 :
    b6r4b_04aab_odBoxOk 4
      ⟨1433, 1441, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_87 :
    b6r4b_04aab_odBoxOk 4
      ⟨1441, 1449, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_88 :
    b6r4b_04aab_odBoxOk 4
      ⟨1449, 1465, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_89 :
    b6r4b_04aab_odBoxOk 4
      ⟨1465, 1481, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_90 :
    b6r4b_04aab_odBoxOk 4
      ⟨1481, 1497, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_91 :
    b6r4b_04aab_odBoxOk 4
      ⟨1497, 1513, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_92 :
    b6r4b_04aab_odBoxOk 4
      ⟨1513, 1529, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_93 :
    b6r4b_04aab_odBoxOk 4
      ⟨1529, 1545, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_94 :
    b6r4b_04aab_odBoxOk 4
      ⟨1545, 1561, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_95 :
    b6r4b_04aab_odBoxOk 4
      ⟨1561, 1577, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_96 :
    b6r4b_04aab_odBoxOk 4
      ⟨1577, 1609, 128, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_97 :
    b6r4b_04aab_odBoxOk 4
      ⟨1609, 1641, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_98 :
    b6r4b_04aab_odBoxOk 4
      ⟨1641, 1673, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_99 :
    b6r4b_04aab_odBoxOk 4
      ⟨1673, 1705, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_100 :
    b6r4b_04aab_odBoxOk 4
      ⟨1705, 1737, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_101 :
    b6r4b_04aab_odBoxOk 4
      ⟨1737, 1769, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_102 :
    b6r4b_04aab_odBoxOk 4
      ⟨1769, 1801, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_103 :
    b6r4b_04aab_odBoxOk 4
      ⟨1801, 1833, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_104 :
    b6r4b_04aab_odBoxOk 4
      ⟨1833, 1865, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_105 :
    b6r4b_04aab_odBoxOk 4
      ⟨1865, 1897, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_106 :
    b6r4b_04aab_odBoxOk 4
      ⟨1897, 1961, 128, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_107 :
    b6r4b_04aab_odBoxOk 4
      ⟨1961, 2025, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_108 :
    b6r4b_04aab_odBoxOk 4
      ⟨2025, 2089, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_109 :
    b6r4b_04aab_odBoxOk 4
      ⟨2089, 2153, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_110 :
    b6r4b_04aab_odBoxOk 4
      ⟨2153, 2217, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_111 :
    b6r4b_04aab_odBoxOk 4
      ⟨2217, 2281, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_112 :
    b6r4b_04aab_odBoxOk 4
      ⟨2281, 2345, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_113 :
    b6r4b_04aab_odBoxOk 4
      ⟨2345, 2409, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_114 :
    b6r4b_04aab_odBoxOk 4
      ⟨2409, 2473, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_115 :
    b6r4b_04aab_odBoxOk 4
      ⟨2473, 2537, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_116 :
    b6r4b_04aab_odBoxOk 4
      ⟨2537, 2665, 128, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_117 :
    b6r4b_04aab_odBoxOk 4
      ⟨2665, 2793, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_118 :
    b6r4b_04aab_odBoxOk 4
      ⟨2793, 2921, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_119 :
    b6r4b_04aab_odBoxOk 4
      ⟨2921, 3049, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_120 :
    b6r4b_04aab_odBoxOk 4
      ⟨3049, 3177, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_121 :
    b6r4b_04aab_odBoxOk 4
      ⟨3177, 3305, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_122 :
    b6r4b_04aab_odBoxOk 4
      ⟨3305, 3433, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_123 :
    b6r4b_04aab_odBoxOk 4
      ⟨3433, 3561, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_124 :
    b6r4b_04aab_odBoxOk 4
      ⟨3561, 3689, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_125 :
    b6r4b_04aab_odBoxOk 4
      ⟨3689, 3817, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_126 :
    b6r4b_04aab_odBoxOk 4
      ⟨3817, 3945, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_127 :
    b6r4b_04aab_odBoxOk 4
      ⟨3945, 4073, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_128 :
    b6r4b_04aab_odBoxOk 4
      ⟨4073, 4329, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_129 :
    b6r4b_04aab_odBoxOk 4
      ⟨4329, 4585, 128, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_130 :
    b6r4b_04aab_odBoxOk 4
      ⟨4585, 4841, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_131 :
    b6r4b_04aab_odBoxOk 4
      ⟨4841, 5097, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_132 :
    b6r4b_04aab_odBoxOk 4
      ⟨5097, 5353, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_133 :
    b6r4b_04aab_odBoxOk 4
      ⟨5353, 5609, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_134 :
    b6r4b_04aab_odBoxOk 4
      ⟨5609, 5865, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_135 :
    b6r4b_04aab_odBoxOk 4
      ⟨5865, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_04aab_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aab_pPos b6r4b_04aab_pNeg b6r4b_04aab_pPosCol b6r4b_04aab_pNegCol
      41416 41423 111960 111968 80000 4
      48 1
      1161 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aab_pPos b6r4b_04aab_pNeg b6r4b_04aab_pPosCol b6r4b_04aab_pNegCol
      41416 41423 111960 111968 80000 4
      48 1
      5 1 (b6r4b_04aab_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_59 <|
  hr
private theorem b6r4b_04aab_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aab_pPos b6r4b_04aab_pNeg b6r4b_04aab_pPosCol b6r4b_04aab_pNegCol
      41416 41423 111960 111968 80000 4
      48 1
      3049 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aab_pPos b6r4b_04aab_pNeg b6r4b_04aab_pPosCol b6r4b_04aab_pNegCol
      41416 41423 111960 111968 80000 4
      48 1
      1161 128 (b6r4b_04aab_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_119 <|
  hr
private theorem b6r4b_04aab_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aab_pPos b6r4b_04aab_pNeg b6r4b_04aab_pPosCol b6r4b_04aab_pNegCol
      41416 41423 111960 111968 80000 4
      48 1
      3049 128 b6r4b_04aab_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_04aab_od4_135 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4b_04aab_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_04aab_pPos b6r4b_04aab_pNeg b6r4b_04aab_pPosCol b6r4b_04aab_pNegCol
      41416 41423 111960 111968 80000 4
      48 1
      5 1 b6r4b_04aab_od4_boxes = true :=
  b6r4b_04aab_od4_ok_s0 <|
  b6r4b_04aab_od4_ok_s1 <|
  b6r4b_04aab_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
