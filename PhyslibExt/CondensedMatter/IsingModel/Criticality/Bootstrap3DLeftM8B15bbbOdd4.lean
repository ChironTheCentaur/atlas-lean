/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbbCore

/-!
# Mixed Odd Chunk 4 for `[0.5155,0.516]x[1.35875,1.36]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m8b_15bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_15bbb_od4_0 :
    m8b_15bbb_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_1 :
    m8b_15bbb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_2 :
    m8b_15bbb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_3 :
    m8b_15bbb_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_4 :
    m8b_15bbb_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_5 :
    m8b_15bbb_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_6 :
    m8b_15bbb_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_7 :
    m8b_15bbb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_8 :
    m8b_15bbb_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_9 :
    m8b_15bbb_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_10 :
    m8b_15bbb_odBoxOk 4
      ⟨90, 91, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_11 :
    m8b_15bbb_odBoxOk 4
      ⟨182, 183, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_12 :
    m8b_15bbb_odBoxOk 4
      ⟨183, 184, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_13 :
    m8b_15bbb_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_14 :
    m8b_15bbb_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_15 :
    m8b_15bbb_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_16 :
    m8b_15bbb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_17 :
    m8b_15bbb_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_18 :
    m8b_15bbb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_19 :
    m8b_15bbb_odBoxOk 4
      ⟨190, 191, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_20 :
    m8b_15bbb_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_21 :
    m8b_15bbb_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_22 :
    m8b_15bbb_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_23 :
    m8b_15bbb_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_24 :
    m8b_15bbb_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_25 :
    m8b_15bbb_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_26 :
    m8b_15bbb_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_27 :
    m8b_15bbb_odBoxOk 4
      ⟨778, 779, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_28 :
    m8b_15bbb_odBoxOk 4
      ⟨779, 780, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_29 :
    m8b_15bbb_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_30 :
    m8b_15bbb_odBoxOk 4
      ⟨781, 782, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_31 :
    m8b_15bbb_odBoxOk 4
      ⟨782, 783, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_32 :
    m8b_15bbb_odBoxOk 4
      ⟨783, 784, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_33 :
    m8b_15bbb_odBoxOk 4
      ⟨784, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_34 :
    m8b_15bbb_odBoxOk 4
      ⟨785, 786, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_35 :
    m8b_15bbb_odBoxOk 4
      ⟨786, 787, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_36 :
    m8b_15bbb_odBoxOk 4
      ⟨787, 789, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_37 :
    m8b_15bbb_odBoxOk 4
      ⟨789, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_38 :
    m8b_15bbb_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_39 :
    m8b_15bbb_odBoxOk 4
      ⟨793, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_40 :
    m8b_15bbb_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_41 :
    m8b_15bbb_odBoxOk 4
      ⟨797, 799, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_42 :
    m8b_15bbb_odBoxOk 4
      ⟨799, 801, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_43 :
    m8b_15bbb_odBoxOk 4
      ⟨801, 805, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_44 :
    m8b_15bbb_odBoxOk 4
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_45 :
    m8b_15bbb_odBoxOk 4
      ⟨809, 813, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_46 :
    m8b_15bbb_odBoxOk 4
      ⟨813, 817, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_47 :
    m8b_15bbb_odBoxOk 4
      ⟨817, 821, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_48 :
    m8b_15bbb_odBoxOk 4
      ⟨821, 825, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_49 :
    m8b_15bbb_odBoxOk 4
      ⟨825, 829, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_50 :
    m8b_15bbb_odBoxOk 4
      ⟨829, 833, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_51 :
    m8b_15bbb_odBoxOk 4
      ⟨833, 837, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_52 :
    m8b_15bbb_odBoxOk 4
      ⟨837, 841, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_53 :
    m8b_15bbb_odBoxOk 4
      ⟨841, 849, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_54 :
    m8b_15bbb_odBoxOk 4
      ⟨849, 857, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_55 :
    m8b_15bbb_odBoxOk 4
      ⟨857, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_56 :
    m8b_15bbb_odBoxOk 4
      ⟨865, 873, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_57 :
    m8b_15bbb_odBoxOk 4
      ⟨873, 881, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_58 :
    m8b_15bbb_odBoxOk 4
      ⟨881, 889, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_59 :
    m8b_15bbb_odBoxOk 4
      ⟨889, 897, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_60 :
    m8b_15bbb_odBoxOk 4
      ⟨897, 905, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_61 :
    m8b_15bbb_odBoxOk 4
      ⟨905, 913, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_62 :
    m8b_15bbb_odBoxOk 4
      ⟨913, 921, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_63 :
    m8b_15bbb_odBoxOk 4
      ⟨921, 929, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_64 :
    m8b_15bbb_odBoxOk 4
      ⟨929, 937, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_65 :
    m8b_15bbb_odBoxOk 4
      ⟨937, 945, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_66 :
    m8b_15bbb_odBoxOk 4
      ⟨945, 953, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_67 :
    m8b_15bbb_odBoxOk 4
      ⟨953, 961, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_68 :
    m8b_15bbb_odBoxOk 4
      ⟨961, 969, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_69 :
    m8b_15bbb_odBoxOk 4
      ⟨969, 977, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_70 :
    m8b_15bbb_odBoxOk 4
      ⟨977, 985, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_71 :
    m8b_15bbb_odBoxOk 4
      ⟨985, 993, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_72 :
    m8b_15bbb_odBoxOk 4
      ⟨993, 1001, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_73 :
    m8b_15bbb_odBoxOk 4
      ⟨1001, 1009, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_74 :
    m8b_15bbb_odBoxOk 4
      ⟨1009, 1017, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_75 :
    m8b_15bbb_odBoxOk 4
      ⟨1017, 1033, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_76 :
    m8b_15bbb_odBoxOk 4
      ⟨1033, 1049, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_77 :
    m8b_15bbb_odBoxOk 4
      ⟨1049, 1065, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_78 :
    m8b_15bbb_odBoxOk 4
      ⟨1065, 1081, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_79 :
    m8b_15bbb_odBoxOk 4
      ⟨1081, 1097, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_80 :
    m8b_15bbb_odBoxOk 4
      ⟨1097, 1113, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_81 :
    m8b_15bbb_odBoxOk 4
      ⟨1113, 1129, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_82 :
    m8b_15bbb_odBoxOk 4
      ⟨1129, 1145, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_83 :
    m8b_15bbb_odBoxOk 4
      ⟨1145, 1161, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_84 :
    m8b_15bbb_odBoxOk 4
      ⟨1161, 1177, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_85 :
    m8b_15bbb_odBoxOk 4
      ⟨1177, 1193, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_86 :
    m8b_15bbb_odBoxOk 4
      ⟨1193, 1209, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_87 :
    m8b_15bbb_odBoxOk 4
      ⟨1209, 1225, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_88 :
    m8b_15bbb_odBoxOk 4
      ⟨1225, 1241, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_89 :
    m8b_15bbb_odBoxOk 4
      ⟨1241, 1257, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_90 :
    m8b_15bbb_odBoxOk 4
      ⟨1257, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_91 :
    m8b_15bbb_odBoxOk 4
      ⟨1273, 1289, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_92 :
    m8b_15bbb_odBoxOk 4
      ⟨1289, 1305, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_93 :
    m8b_15bbb_odBoxOk 4
      ⟨1305, 1321, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_94 :
    m8b_15bbb_odBoxOk 4
      ⟨1321, 1337, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_95 :
    m8b_15bbb_odBoxOk 4
      ⟨1337, 1353, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_96 :
    m8b_15bbb_odBoxOk 4
      ⟨1353, 1369, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_97 :
    m8b_15bbb_odBoxOk 4
      ⟨1369, 1385, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_98 :
    m8b_15bbb_odBoxOk 4
      ⟨1385, 1401, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_99 :
    m8b_15bbb_odBoxOk 4
      ⟨1401, 1417, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_100 :
    m8b_15bbb_odBoxOk 4
      ⟨1417, 1433, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_101 :
    m8b_15bbb_odBoxOk 4
      ⟨1433, 1449, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_102 :
    m8b_15bbb_odBoxOk 4
      ⟨1449, 1465, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_103 :
    m8b_15bbb_odBoxOk 4
      ⟨1465, 1481, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_104 :
    m8b_15bbb_odBoxOk 4
      ⟨1481, 1497, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_105 :
    m8b_15bbb_odBoxOk 4
      ⟨1497, 1513, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_106 :
    m8b_15bbb_odBoxOk 4
      ⟨1513, 1529, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_107 :
    m8b_15bbb_odBoxOk 4
      ⟨1529, 1545, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_108 :
    m8b_15bbb_odBoxOk 4
      ⟨1545, 1561, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_109 :
    m8b_15bbb_odBoxOk 4
      ⟨1561, 1577, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_110 :
    m8b_15bbb_odBoxOk 4
      ⟨1577, 1593, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_111 :
    m8b_15bbb_odBoxOk 4
      ⟨1593, 1609, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_112 :
    m8b_15bbb_odBoxOk 4
      ⟨1609, 1641, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_113 :
    m8b_15bbb_odBoxOk 4
      ⟨1641, 1673, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_114 :
    m8b_15bbb_odBoxOk 4
      ⟨1673, 1705, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_115 :
    m8b_15bbb_odBoxOk 4
      ⟨1705, 1737, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_116 :
    m8b_15bbb_odBoxOk 4
      ⟨1737, 1769, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_117 :
    m8b_15bbb_odBoxOk 4
      ⟨1769, 1801, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_118 :
    m8b_15bbb_odBoxOk 4
      ⟨1801, 1833, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_119 :
    m8b_15bbb_odBoxOk 4
      ⟨1833, 1865, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_120 :
    m8b_15bbb_odBoxOk 4
      ⟨1865, 1897, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_121 :
    m8b_15bbb_odBoxOk 4
      ⟨1897, 1929, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_122 :
    m8b_15bbb_odBoxOk 4
      ⟨1929, 1961, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_123 :
    m8b_15bbb_odBoxOk 4
      ⟨1961, 1993, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_124 :
    m8b_15bbb_odBoxOk 4
      ⟨1993, 2025, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_125 :
    m8b_15bbb_odBoxOk 4
      ⟨2025, 2057, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_126 :
    m8b_15bbb_odBoxOk 4
      ⟨2057, 2089, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_127 :
    m8b_15bbb_odBoxOk 4
      ⟨2089, 2121, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_128 :
    m8b_15bbb_odBoxOk 4
      ⟨2121, 2153, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_129 :
    m8b_15bbb_odBoxOk 4
      ⟨2153, 2217, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_130 :
    m8b_15bbb_odBoxOk 4
      ⟨2217, 2281, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_131 :
    m8b_15bbb_odBoxOk 4
      ⟨2281, 2345, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_132 :
    m8b_15bbb_odBoxOk 4
      ⟨2345, 2409, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_133 :
    m8b_15bbb_odBoxOk 4
      ⟨2409, 2473, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_134 :
    m8b_15bbb_odBoxOk 4
      ⟨2473, 2537, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_135 :
    m8b_15bbb_odBoxOk 4
      ⟨2537, 2601, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_136 :
    m8b_15bbb_odBoxOk 4
      ⟨2601, 2665, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_137 :
    m8b_15bbb_odBoxOk 4
      ⟨2665, 2729, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_138 :
    m8b_15bbb_odBoxOk 4
      ⟨2729, 2793, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_139 :
    m8b_15bbb_odBoxOk 4
      ⟨2793, 2857, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_140 :
    m8b_15bbb_odBoxOk 4
      ⟨2857, 2921, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_141 :
    m8b_15bbb_odBoxOk 4
      ⟨2921, 2985, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_142 :
    m8b_15bbb_odBoxOk 4
      ⟨2985, 3049, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_143 :
    m8b_15bbb_odBoxOk 4
      ⟨3049, 3113, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_144 :
    m8b_15bbb_odBoxOk 4
      ⟨3113, 3241, 128, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_145 :
    m8b_15bbb_odBoxOk 4
      ⟨3241, 3369, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_146 :
    m8b_15bbb_odBoxOk 4
      ⟨3369, 3497, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_147 :
    m8b_15bbb_odBoxOk 4
      ⟨3497, 3625, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_148 :
    m8b_15bbb_odBoxOk 4
      ⟨3625, 3753, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_149 :
    m8b_15bbb_odBoxOk 4
      ⟨3753, 3881, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_150 :
    m8b_15bbb_odBoxOk 4
      ⟨3881, 4009, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_151 :
    m8b_15bbb_odBoxOk 4
      ⟨4009, 4137, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_152 :
    m8b_15bbb_odBoxOk 4
      ⟨4137, 4265, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_153 :
    m8b_15bbb_odBoxOk 4
      ⟨4265, 4393, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_154 :
    m8b_15bbb_odBoxOk 4
      ⟨4393, 4521, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_155 :
    m8b_15bbb_odBoxOk 4
      ⟨4521, 4649, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_156 :
    m8b_15bbb_odBoxOk 4
      ⟨4649, 4777, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_157 :
    m8b_15bbb_odBoxOk 4
      ⟨4777, 4905, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_158 :
    m8b_15bbb_odBoxOk 4
      ⟨4905, 5033, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_159 :
    m8b_15bbb_odBoxOk 4
      ⟨5033, 5289, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_160 :
    m8b_15bbb_odBoxOk 4
      ⟨5289, 5545, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_161 :
    m8b_15bbb_odBoxOk 4
      ⟨5545, 5801, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_162 :
    m8b_15bbb_odBoxOk 4
      ⟨11602, 11945, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_163 :
    m8b_15bbb_odBoxOk 4
      ⟨11945, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbb_pPos m8b_15bbb_pNeg m8b_15bbb_pPosCol m8b_15bbb_pNegCol
      2062 2064 5435 5440 4000 4
      48 1
      897 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbb_pPos m8b_15bbb_pNeg m8b_15bbb_pPosCol m8b_15bbb_pNegCol
      2062 2064 5435 5440 4000 4
      48 1
      5 1 (m8b_15bbb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_59 <|
  hr
private theorem m8b_15bbb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbb_pPos m8b_15bbb_pNeg m8b_15bbb_pPosCol m8b_15bbb_pNegCol
      2062 2064 5435 5440 4000 4
      48 1
      1865 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbb_pPos m8b_15bbb_pNeg m8b_15bbb_pPosCol m8b_15bbb_pNegCol
      2062 2064 5435 5440 4000 4
      48 1
      897 128 (m8b_15bbb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_119 <|
  hr
private theorem m8b_15bbb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbb_pPos m8b_15bbb_pNeg m8b_15bbb_pPosCol m8b_15bbb_pNegCol
      2062 2064 5435 5440 4000 4
      48 1
      1865 128 m8b_15bbb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbb_od4_163 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_15bbb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbb_pPos m8b_15bbb_pNeg m8b_15bbb_pPosCol m8b_15bbb_pNegCol
      2062 2064 5435 5440 4000 4
      48 1
      5 1 m8b_15bbb_od4_boxes = true :=
  m8b_15bbb_od4_ok_s0 <|
  m8b_15bbb_od4_ok_s1 <|
  m8b_15bbb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
