/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH04bCore

/-!
# Mixed Odd Chunk 4 for `[0.51805,0.5184]x[1.38825,1.389063]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b5bh_04b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_04b_od4_0 :
    b5bh_04b_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_1 :
    b5bh_04b_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_2 :
    b5bh_04b_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_3 :
    b5bh_04b_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_4 :
    b5bh_04b_odBoxOk 4
      ⟨42, 43, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_5 :
    b5bh_04b_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_6 :
    b5bh_04b_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_7 :
    b5bh_04b_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_8 :
    b5bh_04b_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_9 :
    b5bh_04b_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_10 :
    b5bh_04b_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_11 :
    b5bh_04b_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_12 :
    b5bh_04b_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_13 :
    b5bh_04b_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_14 :
    b5bh_04b_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_15 :
    b5bh_04b_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_16 :
    b5bh_04b_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_17 :
    b5bh_04b_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_18 :
    b5bh_04b_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_19 :
    b5bh_04b_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_20 :
    b5bh_04b_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_21 :
    b5bh_04b_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_22 :
    b5bh_04b_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_23 :
    b5bh_04b_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_24 :
    b5bh_04b_odBoxOk 4
      ⟨781, 782, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_25 :
    b5bh_04b_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_26 :
    b5bh_04b_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_27 :
    b5bh_04b_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_28 :
    b5bh_04b_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_29 :
    b5bh_04b_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_30 :
    b5bh_04b_odBoxOk 4
      ⟨787, 788, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_31 :
    b5bh_04b_odBoxOk 4
      ⟨788, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_32 :
    b5bh_04b_odBoxOk 4
      ⟨789, 791, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_33 :
    b5bh_04b_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_34 :
    b5bh_04b_odBoxOk 4
      ⟨793, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_35 :
    b5bh_04b_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_36 :
    b5bh_04b_odBoxOk 4
      ⟨797, 801, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_37 :
    b5bh_04b_odBoxOk 4
      ⟨801, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_38 :
    b5bh_04b_odBoxOk 4
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_39 :
    b5bh_04b_odBoxOk 4
      ⟨809, 813, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_40 :
    b5bh_04b_odBoxOk 4
      ⟨813, 817, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_41 :
    b5bh_04b_odBoxOk 4
      ⟨817, 821, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_42 :
    b5bh_04b_odBoxOk 4
      ⟨821, 825, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_43 :
    b5bh_04b_odBoxOk 4
      ⟨825, 833, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_44 :
    b5bh_04b_odBoxOk 4
      ⟨833, 841, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_45 :
    b5bh_04b_odBoxOk 4
      ⟨841, 849, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_46 :
    b5bh_04b_odBoxOk 4
      ⟨849, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_47 :
    b5bh_04b_odBoxOk 4
      ⟨857, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_48 :
    b5bh_04b_odBoxOk 4
      ⟨865, 873, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_49 :
    b5bh_04b_odBoxOk 4
      ⟨873, 881, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_50 :
    b5bh_04b_odBoxOk 4
      ⟨881, 889, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_51 :
    b5bh_04b_odBoxOk 4
      ⟨889, 897, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_52 :
    b5bh_04b_odBoxOk 4
      ⟨897, 905, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_53 :
    b5bh_04b_odBoxOk 4
      ⟨905, 913, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_54 :
    b5bh_04b_odBoxOk 4
      ⟨913, 929, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_55 :
    b5bh_04b_odBoxOk 4
      ⟨929, 945, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_56 :
    b5bh_04b_odBoxOk 4
      ⟨945, 961, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_57 :
    b5bh_04b_odBoxOk 4
      ⟨961, 977, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_58 :
    b5bh_04b_odBoxOk 4
      ⟨977, 993, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_59 :
    b5bh_04b_odBoxOk 4
      ⟨993, 1009, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_60 :
    b5bh_04b_odBoxOk 4
      ⟨1009, 1025, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_61 :
    b5bh_04b_odBoxOk 4
      ⟨1025, 1041, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_62 :
    b5bh_04b_odBoxOk 4
      ⟨1041, 1057, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_63 :
    b5bh_04b_odBoxOk 4
      ⟨1057, 1073, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_64 :
    b5bh_04b_odBoxOk 4
      ⟨1073, 1089, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_65 :
    b5bh_04b_odBoxOk 4
      ⟨1089, 1105, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_66 :
    b5bh_04b_odBoxOk 4
      ⟨1105, 1121, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_67 :
    b5bh_04b_odBoxOk 4
      ⟨1121, 1137, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_68 :
    b5bh_04b_odBoxOk 4
      ⟨1137, 1153, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_69 :
    b5bh_04b_odBoxOk 4
      ⟨1153, 1169, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_70 :
    b5bh_04b_odBoxOk 4
      ⟨1169, 1185, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_71 :
    b5bh_04b_odBoxOk 4
      ⟨1185, 1201, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_72 :
    b5bh_04b_odBoxOk 4
      ⟨1201, 1217, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_73 :
    b5bh_04b_odBoxOk 4
      ⟨1217, 1233, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_74 :
    b5bh_04b_odBoxOk 4
      ⟨1233, 1241, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_75 :
    b5bh_04b_odBoxOk 4
      ⟨1241, 1249, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_76 :
    b5bh_04b_odBoxOk 4
      ⟨1249, 1257, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_77 :
    b5bh_04b_odBoxOk 4
      ⟨1257, 1265, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_78 :
    b5bh_04b_odBoxOk 4
      ⟨1265, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_79 :
    b5bh_04b_odBoxOk 4
      ⟨1273, 1281, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_80 :
    b5bh_04b_odBoxOk 4
      ⟨1281, 1289, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_81 :
    b5bh_04b_odBoxOk 4
      ⟨1289, 1297, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_82 :
    b5bh_04b_odBoxOk 4
      ⟨1297, 1305, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_83 :
    b5bh_04b_odBoxOk 4
      ⟨1305, 1313, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_84 :
    b5bh_04b_odBoxOk 4
      ⟨1313, 1321, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_85 :
    b5bh_04b_odBoxOk 4
      ⟨1321, 1329, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_86 :
    b5bh_04b_odBoxOk 4
      ⟨1329, 1337, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_87 :
    b5bh_04b_odBoxOk 4
      ⟨1337, 1345, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_88 :
    b5bh_04b_odBoxOk 4
      ⟨1345, 1353, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_89 :
    b5bh_04b_odBoxOk 4
      ⟨1353, 1361, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_90 :
    b5bh_04b_odBoxOk 4
      ⟨1361, 1369, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_91 :
    b5bh_04b_odBoxOk 4
      ⟨1369, 1377, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_92 :
    b5bh_04b_odBoxOk 4
      ⟨1377, 1385, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_93 :
    b5bh_04b_odBoxOk 4
      ⟨1385, 1393, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_94 :
    b5bh_04b_odBoxOk 4
      ⟨1393, 1401, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_95 :
    b5bh_04b_odBoxOk 4
      ⟨1401, 1409, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_96 :
    b5bh_04b_odBoxOk 4
      ⟨1409, 1417, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_97 :
    b5bh_04b_odBoxOk 4
      ⟨1417, 1425, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_98 :
    b5bh_04b_odBoxOk 4
      ⟨1425, 1433, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_99 :
    b5bh_04b_odBoxOk 4
      ⟨1433, 1441, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_100 :
    b5bh_04b_odBoxOk 4
      ⟨1441, 1449, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_101 :
    b5bh_04b_odBoxOk 4
      ⟨1449, 1457, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_102 :
    b5bh_04b_odBoxOk 4
      ⟨1457, 1465, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_103 :
    b5bh_04b_odBoxOk 4
      ⟨1465, 1473, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_104 :
    b5bh_04b_odBoxOk 4
      ⟨1473, 1481, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_105 :
    b5bh_04b_odBoxOk 4
      ⟨1481, 1489, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_106 :
    b5bh_04b_odBoxOk 4
      ⟨1489, 1497, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_107 :
    b5bh_04b_odBoxOk 4
      ⟨1497, 1513, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_108 :
    b5bh_04b_odBoxOk 4
      ⟨1513, 1529, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_109 :
    b5bh_04b_odBoxOk 4
      ⟨1529, 1545, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_110 :
    b5bh_04b_odBoxOk 4
      ⟨1545, 1561, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_111 :
    b5bh_04b_odBoxOk 4
      ⟨1561, 1577, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_112 :
    b5bh_04b_odBoxOk 4
      ⟨1577, 1593, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_113 :
    b5bh_04b_odBoxOk 4
      ⟨1593, 1609, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_114 :
    b5bh_04b_odBoxOk 4
      ⟨1609, 1625, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_115 :
    b5bh_04b_odBoxOk 4
      ⟨1625, 1641, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_116 :
    b5bh_04b_odBoxOk 4
      ⟨1641, 1657, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_117 :
    b5bh_04b_odBoxOk 4
      ⟨1657, 1673, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_118 :
    b5bh_04b_odBoxOk 4
      ⟨1673, 1689, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_119 :
    b5bh_04b_odBoxOk 4
      ⟨1689, 1705, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_120 :
    b5bh_04b_odBoxOk 4
      ⟨1705, 1737, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_121 :
    b5bh_04b_odBoxOk 4
      ⟨1737, 1769, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_122 :
    b5bh_04b_odBoxOk 4
      ⟨1769, 1801, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_123 :
    b5bh_04b_odBoxOk 4
      ⟨1801, 1833, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_124 :
    b5bh_04b_odBoxOk 4
      ⟨1833, 1865, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_125 :
    b5bh_04b_odBoxOk 4
      ⟨1865, 1897, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_126 :
    b5bh_04b_odBoxOk 4
      ⟨1897, 1929, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_127 :
    b5bh_04b_odBoxOk 4
      ⟨1929, 1961, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_128 :
    b5bh_04b_odBoxOk 4
      ⟨1961, 1993, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_129 :
    b5bh_04b_odBoxOk 4
      ⟨1993, 2025, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_130 :
    b5bh_04b_odBoxOk 4
      ⟨2025, 2057, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_131 :
    b5bh_04b_odBoxOk 4
      ⟨2057, 2089, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_132 :
    b5bh_04b_odBoxOk 4
      ⟨2089, 2121, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_133 :
    b5bh_04b_odBoxOk 4
      ⟨2121, 2153, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_134 :
    b5bh_04b_odBoxOk 4
      ⟨2153, 2217, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_135 :
    b5bh_04b_odBoxOk 4
      ⟨2217, 2281, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_136 :
    b5bh_04b_odBoxOk 4
      ⟨2281, 2345, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_137 :
    b5bh_04b_odBoxOk 4
      ⟨2345, 2409, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_138 :
    b5bh_04b_odBoxOk 4
      ⟨2409, 2473, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_139 :
    b5bh_04b_odBoxOk 4
      ⟨2473, 2537, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_140 :
    b5bh_04b_odBoxOk 4
      ⟨2537, 2601, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_141 :
    b5bh_04b_odBoxOk 4
      ⟨2601, 2665, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_142 :
    b5bh_04b_odBoxOk 4
      ⟨2665, 2729, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_143 :
    b5bh_04b_odBoxOk 4
      ⟨2729, 2793, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_144 :
    b5bh_04b_odBoxOk 4
      ⟨2793, 2857, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_145 :
    b5bh_04b_odBoxOk 4
      ⟨2857, 2921, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_146 :
    b5bh_04b_odBoxOk 4
      ⟨2921, 2985, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_147 :
    b5bh_04b_odBoxOk 4
      ⟨2985, 3049, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_148 :
    b5bh_04b_odBoxOk 4
      ⟨3049, 3113, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_149 :
    b5bh_04b_odBoxOk 4
      ⟨3113, 3177, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_150 :
    b5bh_04b_odBoxOk 4
      ⟨3177, 3305, 128, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_151 :
    b5bh_04b_odBoxOk 4
      ⟨3305, 3433, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_152 :
    b5bh_04b_odBoxOk 4
      ⟨3433, 3561, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_153 :
    b5bh_04b_odBoxOk 4
      ⟨3561, 3689, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_154 :
    b5bh_04b_odBoxOk 4
      ⟨3689, 3817, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_155 :
    b5bh_04b_odBoxOk 4
      ⟨3817, 3945, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_156 :
    b5bh_04b_odBoxOk 4
      ⟨3945, 4073, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_157 :
    b5bh_04b_odBoxOk 4
      ⟨4073, 4201, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_158 :
    b5bh_04b_odBoxOk 4
      ⟨4201, 4329, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_159 :
    b5bh_04b_odBoxOk 4
      ⟨4329, 4457, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_160 :
    b5bh_04b_odBoxOk 4
      ⟨4457, 4585, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_161 :
    b5bh_04b_odBoxOk 4
      ⟨4585, 4713, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_162 :
    b5bh_04b_odBoxOk 4
      ⟨4713, 4841, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_163 :
    b5bh_04b_odBoxOk 4
      ⟨4841, 4969, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_164 :
    b5bh_04b_odBoxOk 4
      ⟨4969, 5097, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_165 :
    b5bh_04b_odBoxOk 4
      ⟨5097, 5225, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_166 :
    b5bh_04b_odBoxOk 4
      ⟨5225, 5481, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_167 :
    b5bh_04b_odBoxOk 4
      ⟨5481, 5737, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_168 :
    b5bh_04b_odBoxOk 4
      ⟨11474, 11881, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_169 :
    b5bh_04b_odBoxOk 4
      ⟨11881, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_04b_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 4
      48 1
      1009 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 4
      48 1
      5 1 (b5bh_04b_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_59 <|
  hr
private theorem b5bh_04b_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 4
      48 1
      1705 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 4
      48 1
      1009 128 (b5bh_04b_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_119 <|
  hr
private theorem b5bh_04b_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 4
      48 1
      1705 128 b5bh_04b_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_04b_od4_169 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_04b_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_04b_pPos b5bh_04b_pNeg b5bh_04b_pPosCol b5bh_04b_pNegCol
      41444 41472 111060 111125 80000 4
      48 1
      5 1 b5bh_04b_od4_boxes = true :=
  b5bh_04b_od4_ok_s0 <|
  b5bh_04b_od4_ok_s1 <|
  b5bh_04b_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
