/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA04bbCore

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.517]x[1.360781,1.361563]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9aaa_04bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_04bb_od4_0 :
    m9aaa_04bb_odBoxOk 4
      ⟨40, 41, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_1 :
    m9aaa_04bb_odBoxOk 4
      ⟨41, 42, 8, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_2 :
    m9aaa_04bb_odBoxOk 4
      ⟨42, 43, 8, 43, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_3 :
    m9aaa_04bb_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_4 :
    m9aaa_04bb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_5 :
    m9aaa_04bb_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_6 :
    m9aaa_04bb_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_7 :
    m9aaa_04bb_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_8 :
    m9aaa_04bb_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_9 :
    m9aaa_04bb_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_10 :
    m9aaa_04bb_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_11 :
    m9aaa_04bb_odBoxOk 4
      ⟨187, 188, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_12 :
    m9aaa_04bb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_13 :
    m9aaa_04bb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_14 :
    m9aaa_04bb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_15 :
    m9aaa_04bb_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_16 :
    m9aaa_04bb_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_17 :
    m9aaa_04bb_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_18 :
    m9aaa_04bb_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_19 :
    m9aaa_04bb_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_20 :
    m9aaa_04bb_odBoxOk 4
      ⟨776, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_21 :
    m9aaa_04bb_odBoxOk 4
      ⟨777, 778, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_22 :
    m9aaa_04bb_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_23 :
    m9aaa_04bb_odBoxOk 4
      ⟨779, 780, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_24 :
    m9aaa_04bb_odBoxOk 4
      ⟨1560, 1561, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_25 :
    m9aaa_04bb_odBoxOk 4
      ⟨1561, 1562, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_26 :
    m9aaa_04bb_odBoxOk 4
      ⟨1562, 1563, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_27 :
    m9aaa_04bb_odBoxOk 4
      ⟨3126, 3127, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_28 :
    m9aaa_04bb_odBoxOk 4
      ⟨3127, 3128, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_29 :
    m9aaa_04bb_odBoxOk 4
      ⟨3128, 3129, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_30 :
    m9aaa_04bb_odBoxOk 4
      ⟨3129, 3130, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_31 :
    m9aaa_04bb_odBoxOk 4
      ⟨1565, 1566, 256, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_32 :
    m9aaa_04bb_odBoxOk 4
      ⟨1566, 1567, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_33 :
    m9aaa_04bb_odBoxOk 4
      ⟨1567, 1568, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_34 :
    m9aaa_04bb_odBoxOk 4
      ⟨784, 785, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_35 :
    m9aaa_04bb_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_36 :
    m9aaa_04bb_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_37 :
    m9aaa_04bb_odBoxOk 4
      ⟨787, 789, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_38 :
    m9aaa_04bb_odBoxOk 4
      ⟨789, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_39 :
    m9aaa_04bb_odBoxOk 4
      ⟨791, 793, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_40 :
    m9aaa_04bb_odBoxOk 4
      ⟨793, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_41 :
    m9aaa_04bb_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_42 :
    m9aaa_04bb_odBoxOk 4
      ⟨797, 801, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_43 :
    m9aaa_04bb_odBoxOk 4
      ⟨801, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_44 :
    m9aaa_04bb_odBoxOk 4
      ⟨805, 809, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_45 :
    m9aaa_04bb_odBoxOk 4
      ⟨809, 813, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_46 :
    m9aaa_04bb_odBoxOk 4
      ⟨813, 817, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_47 :
    m9aaa_04bb_odBoxOk 4
      ⟨817, 821, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_48 :
    m9aaa_04bb_odBoxOk 4
      ⟨821, 825, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_49 :
    m9aaa_04bb_odBoxOk 4
      ⟨825, 833, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_50 :
    m9aaa_04bb_odBoxOk 4
      ⟨833, 841, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_51 :
    m9aaa_04bb_odBoxOk 4
      ⟨841, 849, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_52 :
    m9aaa_04bb_odBoxOk 4
      ⟨849, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_53 :
    m9aaa_04bb_odBoxOk 4
      ⟨857, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_54 :
    m9aaa_04bb_odBoxOk 4
      ⟨865, 873, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_55 :
    m9aaa_04bb_odBoxOk 4
      ⟨873, 881, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_56 :
    m9aaa_04bb_odBoxOk 4
      ⟨881, 889, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_57 :
    m9aaa_04bb_odBoxOk 4
      ⟨889, 897, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_58 :
    m9aaa_04bb_odBoxOk 4
      ⟨897, 905, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_59 :
    m9aaa_04bb_odBoxOk 4
      ⟨905, 913, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_60 :
    m9aaa_04bb_odBoxOk 4
      ⟨913, 921, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_61 :
    m9aaa_04bb_odBoxOk 4
      ⟨921, 929, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_62 :
    m9aaa_04bb_odBoxOk 4
      ⟨929, 937, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_63 :
    m9aaa_04bb_odBoxOk 4
      ⟨937, 945, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_64 :
    m9aaa_04bb_odBoxOk 4
      ⟨945, 961, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_65 :
    m9aaa_04bb_odBoxOk 4
      ⟨961, 977, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_66 :
    m9aaa_04bb_odBoxOk 4
      ⟨977, 993, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_67 :
    m9aaa_04bb_odBoxOk 4
      ⟨993, 1009, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_68 :
    m9aaa_04bb_odBoxOk 4
      ⟨1009, 1025, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_69 :
    m9aaa_04bb_odBoxOk 4
      ⟨1025, 1041, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_70 :
    m9aaa_04bb_odBoxOk 4
      ⟨1041, 1057, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_71 :
    m9aaa_04bb_odBoxOk 4
      ⟨1057, 1073, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_72 :
    m9aaa_04bb_odBoxOk 4
      ⟨1073, 1089, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_73 :
    m9aaa_04bb_odBoxOk 4
      ⟨1089, 1105, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_74 :
    m9aaa_04bb_odBoxOk 4
      ⟨1105, 1121, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_75 :
    m9aaa_04bb_odBoxOk 4
      ⟨1121, 1137, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_76 :
    m9aaa_04bb_odBoxOk 4
      ⟨1137, 1153, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_77 :
    m9aaa_04bb_odBoxOk 4
      ⟨1153, 1169, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_78 :
    m9aaa_04bb_odBoxOk 4
      ⟨1169, 1185, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_79 :
    m9aaa_04bb_odBoxOk 4
      ⟨1185, 1201, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_80 :
    m9aaa_04bb_odBoxOk 4
      ⟨1201, 1217, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_81 :
    m9aaa_04bb_odBoxOk 4
      ⟨1217, 1233, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_82 :
    m9aaa_04bb_odBoxOk 4
      ⟨1233, 1249, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_83 :
    m9aaa_04bb_odBoxOk 4
      ⟨1249, 1265, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_84 :
    m9aaa_04bb_odBoxOk 4
      ⟨1265, 1281, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_85 :
    m9aaa_04bb_odBoxOk 4
      ⟨1281, 1297, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_86 :
    m9aaa_04bb_odBoxOk 4
      ⟨1297, 1313, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_87 :
    m9aaa_04bb_odBoxOk 4
      ⟨1313, 1329, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_88 :
    m9aaa_04bb_odBoxOk 4
      ⟨1329, 1345, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_89 :
    m9aaa_04bb_odBoxOk 4
      ⟨1345, 1361, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_90 :
    m9aaa_04bb_odBoxOk 4
      ⟨1361, 1377, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_91 :
    m9aaa_04bb_odBoxOk 4
      ⟨1377, 1393, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_92 :
    m9aaa_04bb_odBoxOk 4
      ⟨1393, 1409, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_93 :
    m9aaa_04bb_odBoxOk 4
      ⟨1409, 1425, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_94 :
    m9aaa_04bb_odBoxOk 4
      ⟨1425, 1441, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_95 :
    m9aaa_04bb_odBoxOk 4
      ⟨1441, 1457, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_96 :
    m9aaa_04bb_odBoxOk 4
      ⟨1457, 1473, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_97 :
    m9aaa_04bb_odBoxOk 4
      ⟨1473, 1489, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_98 :
    m9aaa_04bb_odBoxOk 4
      ⟨1489, 1505, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_99 :
    m9aaa_04bb_odBoxOk 4
      ⟨1505, 1521, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_100 :
    m9aaa_04bb_odBoxOk 4
      ⟨1521, 1537, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_101 :
    m9aaa_04bb_odBoxOk 4
      ⟨1537, 1553, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_102 :
    m9aaa_04bb_odBoxOk 4
      ⟨1553, 1569, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_103 :
    m9aaa_04bb_odBoxOk 4
      ⟨1569, 1585, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_104 :
    m9aaa_04bb_odBoxOk 4
      ⟨1585, 1601, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_105 :
    m9aaa_04bb_odBoxOk 4
      ⟨1601, 1617, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_106 :
    m9aaa_04bb_odBoxOk 4
      ⟨1617, 1649, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_107 :
    m9aaa_04bb_odBoxOk 4
      ⟨1649, 1681, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_108 :
    m9aaa_04bb_odBoxOk 4
      ⟨1681, 1713, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_109 :
    m9aaa_04bb_odBoxOk 4
      ⟨1713, 1745, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_110 :
    m9aaa_04bb_odBoxOk 4
      ⟨1745, 1777, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_111 :
    m9aaa_04bb_odBoxOk 4
      ⟨1777, 1809, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_112 :
    m9aaa_04bb_odBoxOk 4
      ⟨1809, 1841, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_113 :
    m9aaa_04bb_odBoxOk 4
      ⟨1841, 1873, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_114 :
    m9aaa_04bb_odBoxOk 4
      ⟨1873, 1905, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_115 :
    m9aaa_04bb_odBoxOk 4
      ⟨1905, 1937, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_116 :
    m9aaa_04bb_odBoxOk 4
      ⟨1937, 1969, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_117 :
    m9aaa_04bb_odBoxOk 4
      ⟨1969, 2001, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_118 :
    m9aaa_04bb_odBoxOk 4
      ⟨2001, 2033, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_119 :
    m9aaa_04bb_odBoxOk 4
      ⟨2033, 2065, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_120 :
    m9aaa_04bb_odBoxOk 4
      ⟨2065, 2097, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_121 :
    m9aaa_04bb_odBoxOk 4
      ⟨2097, 2129, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_122 :
    m9aaa_04bb_odBoxOk 4
      ⟨2129, 2161, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_123 :
    m9aaa_04bb_odBoxOk 4
      ⟨2161, 2225, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_124 :
    m9aaa_04bb_odBoxOk 4
      ⟨2225, 2289, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_125 :
    m9aaa_04bb_odBoxOk 4
      ⟨2289, 2353, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_126 :
    m9aaa_04bb_odBoxOk 4
      ⟨2353, 2417, 128, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_127 :
    m9aaa_04bb_odBoxOk 4
      ⟨2417, 2481, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_128 :
    m9aaa_04bb_odBoxOk 4
      ⟨2481, 2545, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_129 :
    m9aaa_04bb_odBoxOk 4
      ⟨2545, 2609, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_130 :
    m9aaa_04bb_odBoxOk 4
      ⟨2609, 2673, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_131 :
    m9aaa_04bb_odBoxOk 4
      ⟨2673, 2737, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_132 :
    m9aaa_04bb_odBoxOk 4
      ⟨2737, 2801, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_133 :
    m9aaa_04bb_odBoxOk 4
      ⟨2801, 2865, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_134 :
    m9aaa_04bb_odBoxOk 4
      ⟨2865, 2929, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_135 :
    m9aaa_04bb_odBoxOk 4
      ⟨2929, 2993, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_136 :
    m9aaa_04bb_odBoxOk 4
      ⟨2993, 3057, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_137 :
    m9aaa_04bb_odBoxOk 4
      ⟨3057, 3121, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_138 :
    m9aaa_04bb_odBoxOk 4
      ⟨3121, 3185, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_139 :
    m9aaa_04bb_odBoxOk 4
      ⟨3185, 3313, 128, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_140 :
    m9aaa_04bb_odBoxOk 4
      ⟨3313, 3441, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_141 :
    m9aaa_04bb_odBoxOk 4
      ⟨3441, 3569, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_142 :
    m9aaa_04bb_odBoxOk 4
      ⟨3569, 3697, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_143 :
    m9aaa_04bb_odBoxOk 4
      ⟨3697, 3825, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_144 :
    m9aaa_04bb_odBoxOk 4
      ⟨3825, 3953, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_145 :
    m9aaa_04bb_odBoxOk 4
      ⟨3953, 4081, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_146 :
    m9aaa_04bb_odBoxOk 4
      ⟨4081, 4209, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_147 :
    m9aaa_04bb_odBoxOk 4
      ⟨4209, 4337, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_148 :
    m9aaa_04bb_odBoxOk 4
      ⟨4337, 4465, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_149 :
    m9aaa_04bb_odBoxOk 4
      ⟨4465, 4593, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_150 :
    m9aaa_04bb_odBoxOk 4
      ⟨4593, 4721, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_151 :
    m9aaa_04bb_odBoxOk 4
      ⟨4721, 4849, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_152 :
    m9aaa_04bb_odBoxOk 4
      ⟨4849, 4977, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_153 :
    m9aaa_04bb_odBoxOk 4
      ⟨4977, 5105, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_154 :
    m9aaa_04bb_odBoxOk 4
      ⟨5105, 5233, 128, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_155 :
    m9aaa_04bb_odBoxOk 4
      ⟨5233, 5489, 128, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_156 :
    m9aaa_04bb_odBoxOk 4
      ⟨5489, 5745, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_157 :
    m9aaa_04bb_odBoxOk 4
      ⟨11490, 11889, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_158 :
    m9aaa_04bb_odBoxOk 4
      ⟨11889, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04bb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04bb_pPos m9aaa_04bb_pNeg m9aaa_04bb_pPosCol m9aaa_04bb_pNegCol
      16528 16544 43545 43570 32000 4
      48 1
      913 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04bb_pPos m9aaa_04bb_pNeg m9aaa_04bb_pPosCol m9aaa_04bb_pNegCol
      16528 16544 43545 43570 32000 4
      48 1
      5 1 (m9aaa_04bb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_59 <|
  hr
private theorem m9aaa_04bb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04bb_pPos m9aaa_04bb_pNeg m9aaa_04bb_pPosCol m9aaa_04bb_pNegCol
      16528 16544 43545 43570 32000 4
      48 1
      2065 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04bb_pPos m9aaa_04bb_pNeg m9aaa_04bb_pPosCol m9aaa_04bb_pNegCol
      16528 16544 43545 43570 32000 4
      48 1
      913 128 (m9aaa_04bb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_119 <|
  hr
private theorem m9aaa_04bb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04bb_pPos m9aaa_04bb_pNeg m9aaa_04bb_pPosCol m9aaa_04bb_pNegCol
      16528 16544 43545 43570 32000 4
      48 1
      2065 128 m9aaa_04bb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04bb_od4_158 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_04bb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04bb_pPos m9aaa_04bb_pNeg m9aaa_04bb_pPosCol m9aaa_04bb_pNegCol
      16528 16544 43545 43570 32000 4
      48 1
      5 1 m9aaa_04bb_od4_boxes = true :=
  m9aaa_04bb_od4_ok_s0 <|
  m9aaa_04bb_od4_ok_s1 <|
  m9aaa_04bb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
