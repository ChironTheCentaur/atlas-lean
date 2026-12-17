/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B01ababbCore

/-!
# Mixed Odd Chunk 4 for `[0.517744,0.517787]x[1.398375,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6r2b_01ababb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_01ababb_od4_0 :
    b6r2b_01ababb_odBoxOk 4
      ⟨80, 81, 16, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_1 :
    b6r2b_01ababb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_2 :
    b6r2b_01ababb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_3 :
    b6r2b_01ababb_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_4 :
    b6r2b_01ababb_odBoxOk 4
      ⟨85, 87, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_5 :
    b6r2b_01ababb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_6 :
    b6r2b_01ababb_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_7 :
    b6r2b_01ababb_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_8 :
    b6r2b_01ababb_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_9 :
    b6r2b_01ababb_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_10 :
    b6r2b_01ababb_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_11 :
    b6r2b_01ababb_odBoxOk 4
      ⟨93, 94, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_12 :
    b6r2b_01ababb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_13 :
    b6r2b_01ababb_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_14 :
    b6r2b_01ababb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_15 :
    b6r2b_01ababb_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_16 :
    b6r2b_01ababb_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_17 :
    b6r2b_01ababb_odBoxOk 4
      ⟨193, 194, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_18 :
    b6r2b_01ababb_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_19 :
    b6r2b_01ababb_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_20 :
    b6r2b_01ababb_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_21 :
    b6r2b_01ababb_odBoxOk 4
      ⟨391, 392, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_22 :
    b6r2b_01ababb_odBoxOk 4
      ⟨392, 393, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_23 :
    b6r2b_01ababb_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_24 :
    b6r2b_01ababb_odBoxOk 4
      ⟨787, 789, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_25 :
    b6r2b_01ababb_odBoxOk 4
      ⟨789, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_26 :
    b6r2b_01ababb_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_27 :
    b6r2b_01ababb_odBoxOk 4
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_28 :
    b6r2b_01ababb_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_29 :
    b6r2b_01ababb_odBoxOk 4
      ⟨797, 801, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_30 :
    b6r2b_01ababb_odBoxOk 4
      ⟨801, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_31 :
    b6r2b_01ababb_odBoxOk 4
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_32 :
    b6r2b_01ababb_odBoxOk 4
      ⟨809, 813, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_33 :
    b6r2b_01ababb_odBoxOk 4
      ⟨813, 817, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_34 :
    b6r2b_01ababb_odBoxOk 4
      ⟨817, 825, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_35 :
    b6r2b_01ababb_odBoxOk 4
      ⟨825, 833, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_36 :
    b6r2b_01ababb_odBoxOk 4
      ⟨833, 841, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_37 :
    b6r2b_01ababb_odBoxOk 4
      ⟨841, 849, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_38 :
    b6r2b_01ababb_odBoxOk 4
      ⟨849, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_39 :
    b6r2b_01ababb_odBoxOk 4
      ⟨857, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_40 :
    b6r2b_01ababb_odBoxOk 4
      ⟨865, 873, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_41 :
    b6r2b_01ababb_odBoxOk 4
      ⟨873, 881, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_42 :
    b6r2b_01ababb_odBoxOk 4
      ⟨881, 897, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_43 :
    b6r2b_01ababb_odBoxOk 4
      ⟨897, 913, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_44 :
    b6r2b_01ababb_odBoxOk 4
      ⟨913, 929, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_45 :
    b6r2b_01ababb_odBoxOk 4
      ⟨929, 945, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_46 :
    b6r2b_01ababb_odBoxOk 4
      ⟨945, 961, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_47 :
    b6r2b_01ababb_odBoxOk 4
      ⟨961, 977, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_48 :
    b6r2b_01ababb_odBoxOk 4
      ⟨977, 993, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_49 :
    b6r2b_01ababb_odBoxOk 4
      ⟨993, 1009, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_50 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1009, 1025, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_51 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1025, 1041, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_52 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1041, 1057, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_53 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1057, 1073, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_54 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1073, 1089, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_55 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1089, 1105, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_56 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1105, 1121, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_57 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1121, 1137, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_58 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1137, 1153, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_59 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1153, 1169, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_60 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1169, 1185, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_61 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1185, 1201, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_62 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1201, 1217, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_63 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1217, 1233, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_64 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1233, 1249, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_65 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1249, 1265, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_66 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1265, 1273, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_67 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1273, 1281, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_68 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1281, 1289, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_69 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1289, 1297, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_70 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1297, 1305, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_71 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1305, 1313, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_72 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1313, 1321, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_73 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1321, 1329, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_74 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1329, 1337, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_75 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1337, 1345, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_76 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1345, 1353, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_77 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1353, 1361, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_78 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1361, 1369, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_79 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1369, 1377, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_80 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1377, 1385, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_81 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1385, 1393, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_82 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1393, 1401, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_83 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1401, 1409, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_84 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1409, 1417, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_85 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1417, 1425, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_86 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1425, 1433, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_87 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1433, 1449, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_88 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1449, 1465, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_89 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1465, 1481, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_90 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1481, 1497, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_91 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1497, 1513, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_92 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1513, 1529, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_93 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1529, 1545, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_94 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1545, 1561, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_95 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1561, 1577, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_96 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1577, 1609, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_97 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1609, 1641, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_98 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1641, 1673, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_99 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1673, 1705, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_100 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1705, 1737, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_101 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1737, 1769, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_102 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1769, 1801, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_103 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1801, 1833, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_104 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1833, 1865, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_105 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1865, 1929, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_106 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1929, 1993, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_107 :
    b6r2b_01ababb_odBoxOk 4
      ⟨1993, 2057, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_108 :
    b6r2b_01ababb_odBoxOk 4
      ⟨2057, 2121, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_109 :
    b6r2b_01ababb_odBoxOk 4
      ⟨2121, 2185, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_110 :
    b6r2b_01ababb_odBoxOk 4
      ⟨2185, 2249, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_111 :
    b6r2b_01ababb_odBoxOk 4
      ⟨2249, 2313, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_112 :
    b6r2b_01ababb_odBoxOk 4
      ⟨2313, 2377, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_113 :
    b6r2b_01ababb_odBoxOk 4
      ⟨2377, 2441, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_114 :
    b6r2b_01ababb_odBoxOk 4
      ⟨2441, 2505, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_115 :
    b6r2b_01ababb_odBoxOk 4
      ⟨2505, 2633, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_116 :
    b6r2b_01ababb_odBoxOk 4
      ⟨2633, 2761, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_117 :
    b6r2b_01ababb_odBoxOk 4
      ⟨2761, 2889, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_118 :
    b6r2b_01ababb_odBoxOk 4
      ⟨2889, 3017, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_119 :
    b6r2b_01ababb_odBoxOk 4
      ⟨3017, 3145, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_120 :
    b6r2b_01ababb_odBoxOk 4
      ⟨3145, 3273, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_121 :
    b6r2b_01ababb_odBoxOk 4
      ⟨3273, 3401, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_122 :
    b6r2b_01ababb_odBoxOk 4
      ⟨3401, 3529, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_123 :
    b6r2b_01ababb_odBoxOk 4
      ⟨3529, 3657, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_124 :
    b6r2b_01ababb_odBoxOk 4
      ⟨3657, 3785, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_125 :
    b6r2b_01ababb_odBoxOk 4
      ⟨3785, 4041, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_126 :
    b6r2b_01ababb_odBoxOk 4
      ⟨4041, 4297, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_127 :
    b6r2b_01ababb_odBoxOk 4
      ⟨4297, 4553, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_128 :
    b6r2b_01ababb_odBoxOk 4
      ⟨4553, 4809, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_129 :
    b6r2b_01ababb_odBoxOk 4
      ⟨4809, 5065, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_130 :
    b6r2b_01ababb_odBoxOk 4
      ⟨5065, 5321, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_131 :
    b6r2b_01ababb_odBoxOk 4
      ⟨5321, 5577, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_132 :
    b6r2b_01ababb_odBoxOk 4
      ⟨5577, 5833, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_133 :
    b6r2b_01ababb_odBoxOk 4
      ⟨5833, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 4
      48 1
      1169 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 4
      48 1
      5 1 (b6r2b_01ababb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_59 <|
  hr
private theorem b6r2b_01ababb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 4
      48 1
      3145 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 4
      48 1
      1169 128 (b6r2b_01ababb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_119 <|
  hr
private theorem b6r2b_01ababb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 4
      48 1
      3145 128 b6r2b_01ababb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od4_133 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2b_01ababb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 4
      48 1
      5 1 b6r2b_01ababb_od4_boxes = true :=
  b6r2b_01ababb_od4_ok_s0 <|
  b6r2b_01ababb_od4_ok_s1 <|
  b6r2b_01ababb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
