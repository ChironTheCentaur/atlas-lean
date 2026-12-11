/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baCore

/-!
# Mixed Odd Chunk 4 for `[0.51805,0.518225]x[1.396,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6q1_03ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03ba_od4_0 :
    b6q1_03ba_odBoxOk 4
      ⟨320, 321, 64, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_1 :
    b6q1_03ba_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_2 :
    b6q1_03ba_odBoxOk 4
      ⟨323, 327, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_3 :
    b6q1_03ba_odBoxOk 4
      ⟨327, 331, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_4 :
    b6q1_03ba_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_5 :
    b6q1_03ba_odBoxOk 4
      ⟨339, 347, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_6 :
    b6q1_03ba_odBoxOk 4
      ⟨347, 351, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_7 :
    b6q1_03ba_odBoxOk 4
      ⟨351, 355, 64, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_8 :
    b6q1_03ba_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_9 :
    b6q1_03ba_odBoxOk 4
      ⟨359, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_10 :
    b6q1_03ba_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_11 :
    b6q1_03ba_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_12 :
    b6q1_03ba_odBoxOk 4
      ⟨371, 375, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_13 :
    b6q1_03ba_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_14 :
    b6q1_03ba_odBoxOk 4
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_15 :
    b6q1_03ba_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_16 :
    b6q1_03ba_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_17 :
    b6q1_03ba_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_18 :
    b6q1_03ba_odBoxOk 4
      ⟨385, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_19 :
    b6q1_03ba_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_20 :
    b6q1_03ba_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_21 :
    b6q1_03ba_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_22 :
    b6q1_03ba_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_23 :
    b6q1_03ba_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_24 :
    b6q1_03ba_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_25 :
    b6q1_03ba_odBoxOk 4
      ⟨783, 784, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_26 :
    b6q1_03ba_odBoxOk 4
      ⟨784, 785, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_27 :
    b6q1_03ba_odBoxOk 4
      ⟨785, 786, 128, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_28 :
    b6q1_03ba_odBoxOk 4
      ⟨786, 787, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_29 :
    b6q1_03ba_odBoxOk 4
      ⟨787, 788, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_30 :
    b6q1_03ba_odBoxOk 4
      ⟨788, 789, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_31 :
    b6q1_03ba_odBoxOk 4
      ⟨789, 791, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_32 :
    b6q1_03ba_odBoxOk 4
      ⟨791, 793, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_33 :
    b6q1_03ba_odBoxOk 4
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_34 :
    b6q1_03ba_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_35 :
    b6q1_03ba_odBoxOk 4
      ⟨797, 801, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_36 :
    b6q1_03ba_odBoxOk 4
      ⟨801, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_37 :
    b6q1_03ba_odBoxOk 4
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_38 :
    b6q1_03ba_odBoxOk 4
      ⟨809, 813, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_39 :
    b6q1_03ba_odBoxOk 4
      ⟨813, 817, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_40 :
    b6q1_03ba_odBoxOk 4
      ⟨817, 825, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_41 :
    b6q1_03ba_odBoxOk 4
      ⟨825, 833, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_42 :
    b6q1_03ba_odBoxOk 4
      ⟨833, 841, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_43 :
    b6q1_03ba_odBoxOk 4
      ⟨841, 849, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_44 :
    b6q1_03ba_odBoxOk 4
      ⟨849, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_45 :
    b6q1_03ba_odBoxOk 4
      ⟨857, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_46 :
    b6q1_03ba_odBoxOk 4
      ⟨865, 873, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_47 :
    b6q1_03ba_odBoxOk 4
      ⟨873, 881, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_48 :
    b6q1_03ba_odBoxOk 4
      ⟨881, 897, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_49 :
    b6q1_03ba_odBoxOk 4
      ⟨897, 913, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_50 :
    b6q1_03ba_odBoxOk 4
      ⟨913, 929, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_51 :
    b6q1_03ba_odBoxOk 4
      ⟨929, 945, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_52 :
    b6q1_03ba_odBoxOk 4
      ⟨945, 961, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_53 :
    b6q1_03ba_odBoxOk 4
      ⟨961, 977, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_54 :
    b6q1_03ba_odBoxOk 4
      ⟨977, 993, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_55 :
    b6q1_03ba_odBoxOk 4
      ⟨993, 1009, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_56 :
    b6q1_03ba_odBoxOk 4
      ⟨1009, 1025, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_57 :
    b6q1_03ba_odBoxOk 4
      ⟨1025, 1041, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_58 :
    b6q1_03ba_odBoxOk 4
      ⟨1041, 1057, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_59 :
    b6q1_03ba_odBoxOk 4
      ⟨1057, 1073, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_60 :
    b6q1_03ba_odBoxOk 4
      ⟨1073, 1089, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_61 :
    b6q1_03ba_odBoxOk 4
      ⟨1089, 1105, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_62 :
    b6q1_03ba_odBoxOk 4
      ⟨1105, 1121, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_63 :
    b6q1_03ba_odBoxOk 4
      ⟨1121, 1137, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_64 :
    b6q1_03ba_odBoxOk 4
      ⟨1137, 1153, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_65 :
    b6q1_03ba_odBoxOk 4
      ⟨1153, 1169, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_66 :
    b6q1_03ba_odBoxOk 4
      ⟨1169, 1185, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_67 :
    b6q1_03ba_odBoxOk 4
      ⟨1185, 1201, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_68 :
    b6q1_03ba_odBoxOk 4
      ⟨1201, 1217, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_69 :
    b6q1_03ba_odBoxOk 4
      ⟨1217, 1233, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_70 :
    b6q1_03ba_odBoxOk 4
      ⟨1233, 1249, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_71 :
    b6q1_03ba_odBoxOk 4
      ⟨1249, 1265, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_72 :
    b6q1_03ba_odBoxOk 4
      ⟨1265, 1281, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_73 :
    b6q1_03ba_odBoxOk 4
      ⟨1281, 1289, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_74 :
    b6q1_03ba_odBoxOk 4
      ⟨1289, 1297, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_75 :
    b6q1_03ba_odBoxOk 4
      ⟨1297, 1305, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_76 :
    b6q1_03ba_odBoxOk 4
      ⟨1305, 1313, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_77 :
    b6q1_03ba_odBoxOk 4
      ⟨1313, 1321, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_78 :
    b6q1_03ba_odBoxOk 4
      ⟨1321, 1329, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_79 :
    b6q1_03ba_odBoxOk 4
      ⟨1329, 1337, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_80 :
    b6q1_03ba_odBoxOk 4
      ⟨1337, 1345, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_81 :
    b6q1_03ba_odBoxOk 4
      ⟨1345, 1353, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_82 :
    b6q1_03ba_odBoxOk 4
      ⟨1353, 1361, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_83 :
    b6q1_03ba_odBoxOk 4
      ⟨1361, 1369, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_84 :
    b6q1_03ba_odBoxOk 4
      ⟨1369, 1373, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_85 :
    b6q1_03ba_odBoxOk 4
      ⟨1373, 1377, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_86 :
    b6q1_03ba_odBoxOk 4
      ⟨1377, 1381, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_87 :
    b6q1_03ba_odBoxOk 4
      ⟨1381, 1385, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_88 :
    b6q1_03ba_odBoxOk 4
      ⟨1385, 1389, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_89 :
    b6q1_03ba_odBoxOk 4
      ⟨1389, 1393, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_90 :
    b6q1_03ba_odBoxOk 4
      ⟨1393, 1397, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_91 :
    b6q1_03ba_odBoxOk 4
      ⟨1397, 1401, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_92 :
    b6q1_03ba_odBoxOk 4
      ⟨1401, 1405, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_93 :
    b6q1_03ba_odBoxOk 4
      ⟨1405, 1409, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_94 :
    b6q1_03ba_odBoxOk 4
      ⟨1409, 1413, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_95 :
    b6q1_03ba_odBoxOk 4
      ⟨1413, 1417, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_96 :
    b6q1_03ba_odBoxOk 4
      ⟨1417, 1421, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_97 :
    b6q1_03ba_odBoxOk 4
      ⟨1421, 1425, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_98 :
    b6q1_03ba_odBoxOk 4
      ⟨1425, 1429, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_99 :
    b6q1_03ba_odBoxOk 4
      ⟨1429, 1433, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_100 :
    b6q1_03ba_odBoxOk 4
      ⟨1433, 1441, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_101 :
    b6q1_03ba_odBoxOk 4
      ⟨1441, 1449, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_102 :
    b6q1_03ba_odBoxOk 4
      ⟨1449, 1457, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_103 :
    b6q1_03ba_odBoxOk 4
      ⟨1457, 1465, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_104 :
    b6q1_03ba_odBoxOk 4
      ⟨1465, 1473, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_105 :
    b6q1_03ba_odBoxOk 4
      ⟨1473, 1481, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_106 :
    b6q1_03ba_odBoxOk 4
      ⟨1481, 1489, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_107 :
    b6q1_03ba_odBoxOk 4
      ⟨1489, 1497, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_108 :
    b6q1_03ba_odBoxOk 4
      ⟨1497, 1505, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_109 :
    b6q1_03ba_odBoxOk 4
      ⟨1505, 1521, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_110 :
    b6q1_03ba_odBoxOk 4
      ⟨1521, 1537, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_111 :
    b6q1_03ba_odBoxOk 4
      ⟨1537, 1553, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_112 :
    b6q1_03ba_odBoxOk 4
      ⟨1553, 1569, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_113 :
    b6q1_03ba_odBoxOk 4
      ⟨1569, 1585, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_114 :
    b6q1_03ba_odBoxOk 4
      ⟨1585, 1601, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_115 :
    b6q1_03ba_odBoxOk 4
      ⟨1601, 1617, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_116 :
    b6q1_03ba_odBoxOk 4
      ⟨1617, 1633, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_117 :
    b6q1_03ba_odBoxOk 4
      ⟨1633, 1649, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_118 :
    b6q1_03ba_odBoxOk 4
      ⟨1649, 1665, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_119 :
    b6q1_03ba_odBoxOk 4
      ⟨1665, 1697, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_120 :
    b6q1_03ba_odBoxOk 4
      ⟨1697, 1729, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_121 :
    b6q1_03ba_odBoxOk 4
      ⟨1729, 1761, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_122 :
    b6q1_03ba_odBoxOk 4
      ⟨1761, 1793, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_123 :
    b6q1_03ba_odBoxOk 4
      ⟨1793, 1825, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_124 :
    b6q1_03ba_odBoxOk 4
      ⟨1825, 1857, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_125 :
    b6q1_03ba_odBoxOk 4
      ⟨1857, 1889, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_126 :
    b6q1_03ba_odBoxOk 4
      ⟨1889, 1921, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_127 :
    b6q1_03ba_odBoxOk 4
      ⟨1921, 1953, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_128 :
    b6q1_03ba_odBoxOk 4
      ⟨1953, 1985, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_129 :
    b6q1_03ba_odBoxOk 4
      ⟨1985, 2017, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_130 :
    b6q1_03ba_odBoxOk 4
      ⟨2017, 2049, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_131 :
    b6q1_03ba_odBoxOk 4
      ⟨2049, 2113, 128, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_132 :
    b6q1_03ba_odBoxOk 4
      ⟨2113, 2177, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_133 :
    b6q1_03ba_odBoxOk 4
      ⟨2177, 2241, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_134 :
    b6q1_03ba_odBoxOk 4
      ⟨2241, 2305, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_135 :
    b6q1_03ba_odBoxOk 4
      ⟨2305, 2369, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_136 :
    b6q1_03ba_odBoxOk 4
      ⟨2369, 2433, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_137 :
    b6q1_03ba_odBoxOk 4
      ⟨2433, 2497, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_138 :
    b6q1_03ba_odBoxOk 4
      ⟨2497, 2561, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_139 :
    b6q1_03ba_odBoxOk 4
      ⟨2561, 2625, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_140 :
    b6q1_03ba_odBoxOk 4
      ⟨2625, 2689, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_141 :
    b6q1_03ba_odBoxOk 4
      ⟨2689, 2753, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_142 :
    b6q1_03ba_odBoxOk 4
      ⟨2753, 2817, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_143 :
    b6q1_03ba_odBoxOk 4
      ⟨2817, 2881, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_144 :
    b6q1_03ba_odBoxOk 4
      ⟨2881, 2945, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_145 :
    b6q1_03ba_odBoxOk 4
      ⟨2945, 3073, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_146 :
    b6q1_03ba_odBoxOk 4
      ⟨3073, 3201, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_147 :
    b6q1_03ba_odBoxOk 4
      ⟨3201, 3329, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_148 :
    b6q1_03ba_odBoxOk 4
      ⟨3329, 3457, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_149 :
    b6q1_03ba_odBoxOk 4
      ⟨3457, 3585, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_150 :
    b6q1_03ba_odBoxOk 4
      ⟨3585, 3713, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_151 :
    b6q1_03ba_odBoxOk 4
      ⟨3713, 3841, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_152 :
    b6q1_03ba_odBoxOk 4
      ⟨3841, 3969, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_153 :
    b6q1_03ba_odBoxOk 4
      ⟨3969, 4097, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_154 :
    b6q1_03ba_odBoxOk 4
      ⟨4097, 4225, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_155 :
    b6q1_03ba_odBoxOk 4
      ⟨4225, 4353, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_156 :
    b6q1_03ba_odBoxOk 4
      ⟨4353, 4481, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_157 :
    b6q1_03ba_odBoxOk 4
      ⟨4481, 4609, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_158 :
    b6q1_03ba_odBoxOk 4
      ⟨4609, 4737, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_159 :
    b6q1_03ba_odBoxOk 4
      ⟨4737, 4993, 128, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_160 :
    b6q1_03ba_odBoxOk 4
      ⟨4993, 5249, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_161 :
    b6q1_03ba_odBoxOk 4
      ⟨5249, 5505, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_162 :
    b6q1_03ba_odBoxOk 4
      ⟨5505, 5761, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_163 :
    b6q1_03ba_odBoxOk 4
      ⟨11522, 11905, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_164 :
    b6q1_03ba_odBoxOk 4
      ⟨11905, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 4
      48 1
      1073 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 4
      48 1
      5 1 (b6q1_03ba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_59 <|
  hr
private theorem b6q1_03ba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 4
      48 1
      1697 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 4
      48 1
      1073 128 (b6q1_03ba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_119 <|
  hr
private theorem b6q1_03ba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 4
      48 1
      1697 128 b6q1_03ba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od4_164 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6q1_03ba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 4
      48 1
      5 1 b6q1_03ba_od4_boxes = true :=
  b6q1_03ba_od4_ok_s0 <|
  b6q1_03ba_od4_ok_s1 <|
  b6q1_03ba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
