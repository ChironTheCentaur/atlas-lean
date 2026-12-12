/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700baCore

/-!
# Mixed Odd Chunk 4 for `[0.51805,0.518225]x[1.3955,1.396]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6s2t7_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2t7_00ba_od4_0 :
    b6s2t7_00ba_odBoxOk 4
      ⟨320, 321, 64, 43, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_1 :
    b6s2t7_00ba_odBoxOk 4
      ⟨321, 323, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_2 :
    b6s2t7_00ba_odBoxOk 4
      ⟨323, 327, 64, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_3 :
    b6s2t7_00ba_odBoxOk 4
      ⟨327, 331, 64, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_4 :
    b6s2t7_00ba_odBoxOk 4
      ⟨331, 339, 64, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_5 :
    b6s2t7_00ba_odBoxOk 4
      ⟨339, 347, 64, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_6 :
    b6s2t7_00ba_odBoxOk 4
      ⟨347, 355, 64, 43, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_7 :
    b6s2t7_00ba_odBoxOk 4
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_8 :
    b6s2t7_00ba_odBoxOk 4
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_9 :
    b6s2t7_00ba_odBoxOk 4
      ⟨363, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_10 :
    b6s2t7_00ba_odBoxOk 4
      ⟨367, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_11 :
    b6s2t7_00ba_odBoxOk 4
      ⟨371, 375, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_12 :
    b6s2t7_00ba_odBoxOk 4
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_13 :
    b6s2t7_00ba_odBoxOk 4
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_14 :
    b6s2t7_00ba_odBoxOk 4
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_15 :
    b6s2t7_00ba_odBoxOk 4
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_16 :
    b6s2t7_00ba_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_17 :
    b6s2t7_00ba_odBoxOk 4
      ⟨385, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_18 :
    b6s2t7_00ba_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_19 :
    b6s2t7_00ba_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_20 :
    b6s2t7_00ba_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_21 :
    b6s2t7_00ba_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_22 :
    b6s2t7_00ba_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_23 :
    b6s2t7_00ba_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_24 :
    b6s2t7_00ba_odBoxOk 4
      ⟨783, 784, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_25 :
    b6s2t7_00ba_odBoxOk 4
      ⟨784, 785, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_26 :
    b6s2t7_00ba_odBoxOk 4
      ⟨785, 786, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_27 :
    b6s2t7_00ba_odBoxOk 4
      ⟨786, 787, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_28 :
    b6s2t7_00ba_odBoxOk 4
      ⟨787, 788, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_29 :
    b6s2t7_00ba_odBoxOk 4
      ⟨788, 789, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_30 :
    b6s2t7_00ba_odBoxOk 4
      ⟨789, 791, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_31 :
    b6s2t7_00ba_odBoxOk 4
      ⟨791, 793, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_32 :
    b6s2t7_00ba_odBoxOk 4
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_33 :
    b6s2t7_00ba_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_34 :
    b6s2t7_00ba_odBoxOk 4
      ⟨797, 801, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_35 :
    b6s2t7_00ba_odBoxOk 4
      ⟨801, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_36 :
    b6s2t7_00ba_odBoxOk 4
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_37 :
    b6s2t7_00ba_odBoxOk 4
      ⟨809, 813, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_38 :
    b6s2t7_00ba_odBoxOk 4
      ⟨813, 817, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_39 :
    b6s2t7_00ba_odBoxOk 4
      ⟨817, 825, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_40 :
    b6s2t7_00ba_odBoxOk 4
      ⟨825, 833, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_41 :
    b6s2t7_00ba_odBoxOk 4
      ⟨833, 841, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_42 :
    b6s2t7_00ba_odBoxOk 4
      ⟨841, 849, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_43 :
    b6s2t7_00ba_odBoxOk 4
      ⟨849, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_44 :
    b6s2t7_00ba_odBoxOk 4
      ⟨857, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_45 :
    b6s2t7_00ba_odBoxOk 4
      ⟨865, 873, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_46 :
    b6s2t7_00ba_odBoxOk 4
      ⟨873, 881, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_47 :
    b6s2t7_00ba_odBoxOk 4
      ⟨881, 897, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_48 :
    b6s2t7_00ba_odBoxOk 4
      ⟨897, 913, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_49 :
    b6s2t7_00ba_odBoxOk 4
      ⟨913, 929, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_50 :
    b6s2t7_00ba_odBoxOk 4
      ⟨929, 945, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_51 :
    b6s2t7_00ba_odBoxOk 4
      ⟨945, 961, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_52 :
    b6s2t7_00ba_odBoxOk 4
      ⟨961, 977, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_53 :
    b6s2t7_00ba_odBoxOk 4
      ⟨977, 993, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_54 :
    b6s2t7_00ba_odBoxOk 4
      ⟨993, 1009, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_55 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1009, 1025, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_56 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1025, 1041, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_57 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1041, 1057, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_58 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1057, 1073, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_59 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1073, 1089, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_60 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1089, 1105, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_61 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1105, 1121, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_62 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1121, 1137, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_63 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1137, 1153, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_64 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1153, 1169, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_65 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1169, 1185, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_66 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1185, 1201, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_67 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1201, 1217, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_68 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1217, 1233, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_69 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1233, 1249, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_70 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1249, 1265, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_71 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1265, 1281, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_72 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1281, 1297, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_73 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1297, 1305, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_74 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1305, 1313, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_75 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1313, 1321, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_76 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1321, 1329, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_77 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1329, 1337, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_78 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1337, 1345, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_79 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1345, 1353, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_80 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1353, 1361, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_81 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1361, 1369, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_82 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1369, 1377, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_83 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1377, 1385, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_84 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1385, 1393, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_85 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1393, 1397, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_86 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1397, 1401, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_87 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1401, 1405, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_88 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1405, 1409, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_89 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1409, 1413, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_90 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1413, 1417, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_91 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1417, 1421, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_92 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1421, 1429, 128, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_93 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1429, 1437, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_94 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1437, 1445, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_95 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1445, 1453, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_96 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1453, 1461, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_97 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1461, 1469, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_98 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1469, 1477, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_99 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1477, 1485, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_100 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1485, 1493, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_101 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1493, 1501, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_102 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1501, 1517, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_103 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1517, 1533, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_104 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1533, 1549, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_105 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1549, 1565, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_106 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1565, 1581, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_107 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1581, 1597, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_108 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1597, 1613, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_109 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1613, 1629, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_110 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1629, 1645, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_111 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1645, 1661, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_112 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1661, 1693, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_113 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1693, 1725, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_114 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1725, 1757, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_115 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1757, 1789, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_116 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1789, 1821, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_117 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1821, 1853, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_118 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1853, 1885, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_119 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1885, 1917, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_120 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1917, 1949, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_121 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1949, 1981, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_122 :
    b6s2t7_00ba_odBoxOk 4
      ⟨1981, 2013, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_123 :
    b6s2t7_00ba_odBoxOk 4
      ⟨2013, 2045, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_124 :
    b6s2t7_00ba_odBoxOk 4
      ⟨2045, 2109, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_125 :
    b6s2t7_00ba_odBoxOk 4
      ⟨2109, 2173, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_126 :
    b6s2t7_00ba_odBoxOk 4
      ⟨2173, 2237, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_127 :
    b6s2t7_00ba_odBoxOk 4
      ⟨2237, 2301, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_128 :
    b6s2t7_00ba_odBoxOk 4
      ⟨2301, 2365, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_129 :
    b6s2t7_00ba_odBoxOk 4
      ⟨2365, 2429, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_130 :
    b6s2t7_00ba_odBoxOk 4
      ⟨2429, 2493, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_131 :
    b6s2t7_00ba_odBoxOk 4
      ⟨2493, 2557, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_132 :
    b6s2t7_00ba_odBoxOk 4
      ⟨2557, 2621, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_133 :
    b6s2t7_00ba_odBoxOk 4
      ⟨2621, 2685, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_134 :
    b6s2t7_00ba_odBoxOk 4
      ⟨2685, 2749, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_135 :
    b6s2t7_00ba_odBoxOk 4
      ⟨2749, 2813, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_136 :
    b6s2t7_00ba_odBoxOk 4
      ⟨2813, 2877, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_137 :
    b6s2t7_00ba_odBoxOk 4
      ⟨2877, 2941, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_138 :
    b6s2t7_00ba_odBoxOk 4
      ⟨2941, 3069, 128, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_139 :
    b6s2t7_00ba_odBoxOk 4
      ⟨3069, 3197, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_140 :
    b6s2t7_00ba_odBoxOk 4
      ⟨3197, 3325, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_141 :
    b6s2t7_00ba_odBoxOk 4
      ⟨3325, 3453, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_142 :
    b6s2t7_00ba_odBoxOk 4
      ⟨3453, 3581, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_143 :
    b6s2t7_00ba_odBoxOk 4
      ⟨3581, 3709, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_144 :
    b6s2t7_00ba_odBoxOk 4
      ⟨3709, 3837, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_145 :
    b6s2t7_00ba_odBoxOk 4
      ⟨3837, 3965, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_146 :
    b6s2t7_00ba_odBoxOk 4
      ⟨3965, 4093, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_147 :
    b6s2t7_00ba_odBoxOk 4
      ⟨4093, 4221, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_148 :
    b6s2t7_00ba_odBoxOk 4
      ⟨4221, 4349, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_149 :
    b6s2t7_00ba_odBoxOk 4
      ⟨4349, 4477, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_150 :
    b6s2t7_00ba_odBoxOk 4
      ⟨4477, 4605, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_151 :
    b6s2t7_00ba_odBoxOk 4
      ⟨4605, 4733, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_152 :
    b6s2t7_00ba_odBoxOk 4
      ⟨4733, 4989, 128, 12, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_153 :
    b6s2t7_00ba_odBoxOk 4
      ⟨4989, 5245, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_154 :
    b6s2t7_00ba_odBoxOk 4
      ⟨5245, 5501, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_155 :
    b6s2t7_00ba_odBoxOk 4
      ⟨5501, 5757, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_156 :
    b6s2t7_00ba_odBoxOk 4
      ⟨11514, 11901, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_157 :
    b6s2t7_00ba_odBoxOk 4
      ⟨11901, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_pPos b6s2t7_00ba_pNeg b6s2t7_00ba_pPosCol b6s2t7_00ba_pNegCol
      20722 20729 55820 55840 40000 4
      48 1
      1089 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_pPos b6s2t7_00ba_pNeg b6s2t7_00ba_pPosCol b6s2t7_00ba_pNegCol
      20722 20729 55820 55840 40000 4
      48 1
      5 1 (b6s2t7_00ba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_59 <|
  hr
private theorem b6s2t7_00ba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_pPos b6s2t7_00ba_pNeg b6s2t7_00ba_pPosCol b6s2t7_00ba_pNegCol
      20722 20729 55820 55840 40000 4
      48 1
      1917 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_pPos b6s2t7_00ba_pNeg b6s2t7_00ba_pPosCol b6s2t7_00ba_pNegCol
      20722 20729 55820 55840 40000 4
      48 1
      1089 128 (b6s2t7_00ba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_119 <|
  hr
private theorem b6s2t7_00ba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_pPos b6s2t7_00ba_pNeg b6s2t7_00ba_pPosCol b6s2t7_00ba_pNegCol
      20722 20729 55820 55840 40000 4
      48 1
      1917 128 b6s2t7_00ba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_od4_157 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2t7_00ba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_pPos b6s2t7_00ba_pNeg b6s2t7_00ba_pPosCol b6s2t7_00ba_pNegCol
      20722 20729 55820 55840 40000 4
      48 1
      5 1 b6s2t7_00ba_od4_boxes = true :=
  b6s2t7_00ba_od4_ok_s0 <|
  b6s2t7_00ba_od4_ok_s1 <|
  b6s2t7_00ba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
