/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB07aaCore

/-!
# Mixed Odd Chunk 4 for `[0.516,0.5165]x[1.370937,1.371719]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9aab_07aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_07aa_od4_0 :
    m9aab_07aa_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_1 :
    m9aab_07aa_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_2 :
    m9aab_07aa_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_3 :
    m9aab_07aa_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_4 :
    m9aab_07aa_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_5 :
    m9aab_07aa_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_6 :
    m9aab_07aa_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_7 :
    m9aab_07aa_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_8 :
    m9aab_07aa_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_9 :
    m9aab_07aa_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_10 :
    m9aab_07aa_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_11 :
    m9aab_07aa_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_12 :
    m9aab_07aa_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_13 :
    m9aab_07aa_odBoxOk 4
      ⟨185, 186, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_14 :
    m9aab_07aa_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_15 :
    m9aab_07aa_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_16 :
    m9aab_07aa_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_17 :
    m9aab_07aa_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_18 :
    m9aab_07aa_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_19 :
    m9aab_07aa_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_20 :
    m9aab_07aa_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_21 :
    m9aab_07aa_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_22 :
    m9aab_07aa_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_23 :
    m9aab_07aa_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_24 :
    m9aab_07aa_odBoxOk 4
      ⟨388, 389, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_25 :
    m9aab_07aa_odBoxOk 4
      ⟨778, 779, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_26 :
    m9aab_07aa_odBoxOk 4
      ⟨779, 780, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_27 :
    m9aab_07aa_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_28 :
    m9aab_07aa_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_29 :
    m9aab_07aa_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_30 :
    m9aab_07aa_odBoxOk 4
      ⟨783, 784, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_31 :
    m9aab_07aa_odBoxOk 4
      ⟨784, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_32 :
    m9aab_07aa_odBoxOk 4
      ⟨785, 787, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_33 :
    m9aab_07aa_odBoxOk 4
      ⟨787, 789, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_34 :
    m9aab_07aa_odBoxOk 4
      ⟨789, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_35 :
    m9aab_07aa_odBoxOk 4
      ⟨791, 793, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_36 :
    m9aab_07aa_odBoxOk 4
      ⟨793, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_37 :
    m9aab_07aa_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_38 :
    m9aab_07aa_odBoxOk 4
      ⟨797, 801, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_39 :
    m9aab_07aa_odBoxOk 4
      ⟨801, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_40 :
    m9aab_07aa_odBoxOk 4
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_41 :
    m9aab_07aa_odBoxOk 4
      ⟨809, 813, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_42 :
    m9aab_07aa_odBoxOk 4
      ⟨813, 817, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_43 :
    m9aab_07aa_odBoxOk 4
      ⟨817, 821, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_44 :
    m9aab_07aa_odBoxOk 4
      ⟨821, 825, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_45 :
    m9aab_07aa_odBoxOk 4
      ⟨825, 833, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_46 :
    m9aab_07aa_odBoxOk 4
      ⟨833, 841, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_47 :
    m9aab_07aa_odBoxOk 4
      ⟨841, 849, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_48 :
    m9aab_07aa_odBoxOk 4
      ⟨849, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_49 :
    m9aab_07aa_odBoxOk 4
      ⟨857, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_50 :
    m9aab_07aa_odBoxOk 4
      ⟨865, 873, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_51 :
    m9aab_07aa_odBoxOk 4
      ⟨873, 881, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_52 :
    m9aab_07aa_odBoxOk 4
      ⟨881, 889, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_53 :
    m9aab_07aa_odBoxOk 4
      ⟨889, 897, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_54 :
    m9aab_07aa_odBoxOk 4
      ⟨897, 905, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_55 :
    m9aab_07aa_odBoxOk 4
      ⟨905, 913, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_56 :
    m9aab_07aa_odBoxOk 4
      ⟨913, 921, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_57 :
    m9aab_07aa_odBoxOk 4
      ⟨921, 929, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_58 :
    m9aab_07aa_odBoxOk 4
      ⟨929, 937, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_59 :
    m9aab_07aa_odBoxOk 4
      ⟨937, 945, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_60 :
    m9aab_07aa_odBoxOk 4
      ⟨945, 953, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_61 :
    m9aab_07aa_odBoxOk 4
      ⟨953, 961, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_62 :
    m9aab_07aa_odBoxOk 4
      ⟨961, 977, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_63 :
    m9aab_07aa_odBoxOk 4
      ⟨977, 993, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_64 :
    m9aab_07aa_odBoxOk 4
      ⟨993, 1009, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_65 :
    m9aab_07aa_odBoxOk 4
      ⟨1009, 1025, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_66 :
    m9aab_07aa_odBoxOk 4
      ⟨1025, 1041, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_67 :
    m9aab_07aa_odBoxOk 4
      ⟨1041, 1057, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_68 :
    m9aab_07aa_odBoxOk 4
      ⟨1057, 1073, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_69 :
    m9aab_07aa_odBoxOk 4
      ⟨1073, 1089, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_70 :
    m9aab_07aa_odBoxOk 4
      ⟨1089, 1105, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_71 :
    m9aab_07aa_odBoxOk 4
      ⟨1105, 1121, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_72 :
    m9aab_07aa_odBoxOk 4
      ⟨1121, 1137, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_73 :
    m9aab_07aa_odBoxOk 4
      ⟨1137, 1153, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_74 :
    m9aab_07aa_odBoxOk 4
      ⟨1153, 1169, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_75 :
    m9aab_07aa_odBoxOk 4
      ⟨1169, 1185, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_76 :
    m9aab_07aa_odBoxOk 4
      ⟨1185, 1193, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_77 :
    m9aab_07aa_odBoxOk 4
      ⟨1193, 1201, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_78 :
    m9aab_07aa_odBoxOk 4
      ⟨1201, 1209, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_79 :
    m9aab_07aa_odBoxOk 4
      ⟨1209, 1217, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_80 :
    m9aab_07aa_odBoxOk 4
      ⟨1217, 1225, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_81 :
    m9aab_07aa_odBoxOk 4
      ⟨1225, 1233, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_82 :
    m9aab_07aa_odBoxOk 4
      ⟨1233, 1241, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_83 :
    m9aab_07aa_odBoxOk 4
      ⟨1241, 1249, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_84 :
    m9aab_07aa_odBoxOk 4
      ⟨1249, 1257, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_85 :
    m9aab_07aa_odBoxOk 4
      ⟨1257, 1265, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_86 :
    m9aab_07aa_odBoxOk 4
      ⟨1265, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_87 :
    m9aab_07aa_odBoxOk 4
      ⟨1273, 1281, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_88 :
    m9aab_07aa_odBoxOk 4
      ⟨1281, 1289, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_89 :
    m9aab_07aa_odBoxOk 4
      ⟨1289, 1297, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_90 :
    m9aab_07aa_odBoxOk 4
      ⟨1297, 1305, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_91 :
    m9aab_07aa_odBoxOk 4
      ⟨1305, 1313, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_92 :
    m9aab_07aa_odBoxOk 4
      ⟨1313, 1321, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_93 :
    m9aab_07aa_odBoxOk 4
      ⟨1321, 1329, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_94 :
    m9aab_07aa_odBoxOk 4
      ⟨1329, 1337, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_95 :
    m9aab_07aa_odBoxOk 4
      ⟨1337, 1345, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_96 :
    m9aab_07aa_odBoxOk 4
      ⟨1345, 1353, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_97 :
    m9aab_07aa_odBoxOk 4
      ⟨1353, 1361, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_98 :
    m9aab_07aa_odBoxOk 4
      ⟨1361, 1369, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_99 :
    m9aab_07aa_odBoxOk 4
      ⟨1369, 1385, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_100 :
    m9aab_07aa_odBoxOk 4
      ⟨1385, 1401, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_101 :
    m9aab_07aa_odBoxOk 4
      ⟨1401, 1417, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_102 :
    m9aab_07aa_odBoxOk 4
      ⟨1417, 1433, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_103 :
    m9aab_07aa_odBoxOk 4
      ⟨1433, 1449, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_104 :
    m9aab_07aa_odBoxOk 4
      ⟨1449, 1465, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_105 :
    m9aab_07aa_odBoxOk 4
      ⟨1465, 1481, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_106 :
    m9aab_07aa_odBoxOk 4
      ⟨1481, 1497, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_107 :
    m9aab_07aa_odBoxOk 4
      ⟨1497, 1513, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_108 :
    m9aab_07aa_odBoxOk 4
      ⟨1513, 1529, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_109 :
    m9aab_07aa_odBoxOk 4
      ⟨1529, 1545, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_110 :
    m9aab_07aa_odBoxOk 4
      ⟨1545, 1561, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_111 :
    m9aab_07aa_odBoxOk 4
      ⟨1561, 1577, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_112 :
    m9aab_07aa_odBoxOk 4
      ⟨1577, 1593, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_113 :
    m9aab_07aa_odBoxOk 4
      ⟨1593, 1609, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_114 :
    m9aab_07aa_odBoxOk 4
      ⟨1609, 1625, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_115 :
    m9aab_07aa_odBoxOk 4
      ⟨1625, 1641, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_116 :
    m9aab_07aa_odBoxOk 4
      ⟨1641, 1657, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_117 :
    m9aab_07aa_odBoxOk 4
      ⟨1657, 1673, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_118 :
    m9aab_07aa_odBoxOk 4
      ⟨1673, 1705, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_119 :
    m9aab_07aa_odBoxOk 4
      ⟨1705, 1737, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_120 :
    m9aab_07aa_odBoxOk 4
      ⟨1737, 1769, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_121 :
    m9aab_07aa_odBoxOk 4
      ⟨1769, 1801, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_122 :
    m9aab_07aa_odBoxOk 4
      ⟨1801, 1833, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_123 :
    m9aab_07aa_odBoxOk 4
      ⟨1833, 1865, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_124 :
    m9aab_07aa_odBoxOk 4
      ⟨1865, 1897, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_125 :
    m9aab_07aa_odBoxOk 4
      ⟨1897, 1929, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_126 :
    m9aab_07aa_odBoxOk 4
      ⟨1929, 1961, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_127 :
    m9aab_07aa_odBoxOk 4
      ⟨1961, 1993, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_128 :
    m9aab_07aa_odBoxOk 4
      ⟨1993, 2025, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_129 :
    m9aab_07aa_odBoxOk 4
      ⟨2025, 2057, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_130 :
    m9aab_07aa_odBoxOk 4
      ⟨2057, 2089, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_131 :
    m9aab_07aa_odBoxOk 4
      ⟨2089, 2121, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_132 :
    m9aab_07aa_odBoxOk 4
      ⟨2121, 2153, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_133 :
    m9aab_07aa_odBoxOk 4
      ⟨2153, 2185, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_134 :
    m9aab_07aa_odBoxOk 4
      ⟨2185, 2217, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_135 :
    m9aab_07aa_odBoxOk 4
      ⟨2217, 2281, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_136 :
    m9aab_07aa_odBoxOk 4
      ⟨2281, 2345, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_137 :
    m9aab_07aa_odBoxOk 4
      ⟨2345, 2409, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_138 :
    m9aab_07aa_odBoxOk 4
      ⟨2409, 2473, 128, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_139 :
    m9aab_07aa_odBoxOk 4
      ⟨2473, 2537, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_140 :
    m9aab_07aa_odBoxOk 4
      ⟨2537, 2601, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_141 :
    m9aab_07aa_odBoxOk 4
      ⟨2601, 2665, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_142 :
    m9aab_07aa_odBoxOk 4
      ⟨2665, 2729, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_143 :
    m9aab_07aa_odBoxOk 4
      ⟨2729, 2793, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_144 :
    m9aab_07aa_odBoxOk 4
      ⟨2793, 2857, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_145 :
    m9aab_07aa_odBoxOk 4
      ⟨2857, 2921, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_146 :
    m9aab_07aa_odBoxOk 4
      ⟨2921, 2985, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_147 :
    m9aab_07aa_odBoxOk 4
      ⟨2985, 3049, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_148 :
    m9aab_07aa_odBoxOk 4
      ⟨3049, 3113, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_149 :
    m9aab_07aa_odBoxOk 4
      ⟨3113, 3177, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_150 :
    m9aab_07aa_odBoxOk 4
      ⟨3177, 3241, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_151 :
    m9aab_07aa_odBoxOk 4
      ⟨3241, 3305, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_152 :
    m9aab_07aa_odBoxOk 4
      ⟨3305, 3369, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_153 :
    m9aab_07aa_odBoxOk 4
      ⟨3369, 3497, 128, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_154 :
    m9aab_07aa_odBoxOk 4
      ⟨3497, 3625, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_155 :
    m9aab_07aa_odBoxOk 4
      ⟨3625, 3753, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_156 :
    m9aab_07aa_odBoxOk 4
      ⟨3753, 3881, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_157 :
    m9aab_07aa_odBoxOk 4
      ⟨3881, 4009, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_158 :
    m9aab_07aa_odBoxOk 4
      ⟨4009, 4137, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_159 :
    m9aab_07aa_odBoxOk 4
      ⟨4137, 4265, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_160 :
    m9aab_07aa_odBoxOk 4
      ⟨4265, 4393, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_161 :
    m9aab_07aa_odBoxOk 4
      ⟨4393, 4521, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_162 :
    m9aab_07aa_odBoxOk 4
      ⟨4521, 4649, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_163 :
    m9aab_07aa_odBoxOk 4
      ⟨4649, 4777, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_164 :
    m9aab_07aa_odBoxOk 4
      ⟨4777, 4905, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_165 :
    m9aab_07aa_odBoxOk 4
      ⟨4905, 5033, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_166 :
    m9aab_07aa_odBoxOk 4
      ⟨5033, 5161, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_167 :
    m9aab_07aa_odBoxOk 4
      ⟨5161, 5289, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_168 :
    m9aab_07aa_odBoxOk 4
      ⟨5289, 5417, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_169 :
    m9aab_07aa_odBoxOk 4
      ⟨5417, 5545, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_170 :
    m9aab_07aa_odBoxOk 4
      ⟨5545, 5673, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_171 :
    m9aab_07aa_odBoxOk 4
      ⟨5673, 5929, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_172 :
    m9aab_07aa_odBoxOk 4
      ⟨5929, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_07aa_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 4
      48 1
      945 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 4
      48 1
      5 1 (m9aab_07aa_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_59 <|
  hr
private theorem m9aab_07aa_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 4
      48 1
      1737 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 4
      48 1
      945 128 (m9aab_07aa_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_119 <|
  hr
private theorem m9aab_07aa_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 4
      48 1
      1737 128 m9aab_07aa_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_07aa_od4_172 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aab_07aa_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_07aa_pPos m9aab_07aa_pNeg m9aab_07aa_pPosCol m9aab_07aa_pNegCol
      16512 16528 43870 43895 32000 4
      48 1
      5 1 m9aab_07aa_od4_boxes = true :=
  m9aab_07aa_od4_ok_s0 <|
  m9aab_07aa_od4_ok_s1 <|
  m9aab_07aa_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
