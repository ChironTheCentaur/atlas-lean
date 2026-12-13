/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500aCore

/-!
# Mixed Odd Chunk 4 for `[0.5177,0.5184]x[1.382083,1.382792]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b5art5_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00a_od4_0 :
    b5art5_00a_odBoxOk 4
      ⟨40, 41, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_1 :
    b5art5_00a_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_2 :
    b5art5_00a_odBoxOk 4
      ⟨83, 84, 16, 43, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_3 :
    b5art5_00a_odBoxOk 4
      ⟨84, 85, 16, 43, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_4 :
    b5art5_00a_odBoxOk 4
      ⟨85, 86, 16, 43, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_5 :
    b5art5_00a_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_6 :
    b5art5_00a_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_7 :
    b5art5_00a_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_8 :
    b5art5_00a_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_9 :
    b5art5_00a_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_10 :
    b5art5_00a_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_11 :
    b5art5_00a_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_12 :
    b5art5_00a_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_13 :
    b5art5_00a_odBoxOk 4
      ⟨187, 188, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_14 :
    b5art5_00a_odBoxOk 4
      ⟨188, 189, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_15 :
    b5art5_00a_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_16 :
    b5art5_00a_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_17 :
    b5art5_00a_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_18 :
    b5art5_00a_odBoxOk 4
      ⟨192, 193, 32, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_19 :
    b5art5_00a_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_20 :
    b5art5_00a_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_21 :
    b5art5_00a_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_22 :
    b5art5_00a_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_23 :
    b5art5_00a_odBoxOk 4
      ⟨390, 391, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_24 :
    b5art5_00a_odBoxOk 4
      ⟨782, 783, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_25 :
    b5art5_00a_odBoxOk 4
      ⟨783, 784, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_26 :
    b5art5_00a_odBoxOk 4
      ⟨784, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_27 :
    b5art5_00a_odBoxOk 4
      ⟨785, 786, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_28 :
    b5art5_00a_odBoxOk 4
      ⟨786, 787, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_29 :
    b5art5_00a_odBoxOk 4
      ⟨787, 788, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_30 :
    b5art5_00a_odBoxOk 4
      ⟨788, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_31 :
    b5art5_00a_odBoxOk 4
      ⟨789, 791, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_32 :
    b5art5_00a_odBoxOk 4
      ⟨791, 793, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_33 :
    b5art5_00a_odBoxOk 4
      ⟨793, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_34 :
    b5art5_00a_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_35 :
    b5art5_00a_odBoxOk 4
      ⟨797, 799, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_36 :
    b5art5_00a_odBoxOk 4
      ⟨799, 801, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_37 :
    b5art5_00a_odBoxOk 4
      ⟨801, 805, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_38 :
    b5art5_00a_odBoxOk 4
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_39 :
    b5art5_00a_odBoxOk 4
      ⟨809, 813, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_40 :
    b5art5_00a_odBoxOk 4
      ⟨813, 817, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_41 :
    b5art5_00a_odBoxOk 4
      ⟨817, 821, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_42 :
    b5art5_00a_odBoxOk 4
      ⟨821, 825, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_43 :
    b5art5_00a_odBoxOk 4
      ⟨825, 829, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_44 :
    b5art5_00a_odBoxOk 4
      ⟨829, 833, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_45 :
    b5art5_00a_odBoxOk 4
      ⟨833, 841, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_46 :
    b5art5_00a_odBoxOk 4
      ⟨841, 849, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_47 :
    b5art5_00a_odBoxOk 4
      ⟨849, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_48 :
    b5art5_00a_odBoxOk 4
      ⟨857, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_49 :
    b5art5_00a_odBoxOk 4
      ⟨865, 873, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_50 :
    b5art5_00a_odBoxOk 4
      ⟨873, 881, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_51 :
    b5art5_00a_odBoxOk 4
      ⟨881, 889, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_52 :
    b5art5_00a_odBoxOk 4
      ⟨889, 897, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_53 :
    b5art5_00a_odBoxOk 4
      ⟨897, 905, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_54 :
    b5art5_00a_odBoxOk 4
      ⟨905, 913, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_55 :
    b5art5_00a_odBoxOk 4
      ⟨913, 921, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_56 :
    b5art5_00a_odBoxOk 4
      ⟨921, 929, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_57 :
    b5art5_00a_odBoxOk 4
      ⟨929, 937, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_58 :
    b5art5_00a_odBoxOk 4
      ⟨937, 945, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_59 :
    b5art5_00a_odBoxOk 4
      ⟨945, 953, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_60 :
    b5art5_00a_odBoxOk 4
      ⟨953, 961, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_61 :
    b5art5_00a_odBoxOk 4
      ⟨961, 969, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_62 :
    b5art5_00a_odBoxOk 4
      ⟨969, 977, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_63 :
    b5art5_00a_odBoxOk 4
      ⟨977, 985, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_64 :
    b5art5_00a_odBoxOk 4
      ⟨985, 993, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_65 :
    b5art5_00a_odBoxOk 4
      ⟨993, 1009, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_66 :
    b5art5_00a_odBoxOk 4
      ⟨1009, 1025, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_67 :
    b5art5_00a_odBoxOk 4
      ⟨1025, 1041, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_68 :
    b5art5_00a_odBoxOk 4
      ⟨1041, 1057, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_69 :
    b5art5_00a_odBoxOk 4
      ⟨1057, 1073, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_70 :
    b5art5_00a_odBoxOk 4
      ⟨1073, 1089, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_71 :
    b5art5_00a_odBoxOk 4
      ⟨1089, 1105, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_72 :
    b5art5_00a_odBoxOk 4
      ⟨1105, 1121, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_73 :
    b5art5_00a_odBoxOk 4
      ⟨1121, 1137, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_74 :
    b5art5_00a_odBoxOk 4
      ⟨1137, 1153, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_75 :
    b5art5_00a_odBoxOk 4
      ⟨1153, 1169, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_76 :
    b5art5_00a_odBoxOk 4
      ⟨1169, 1185, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_77 :
    b5art5_00a_odBoxOk 4
      ⟨1185, 1201, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_78 :
    b5art5_00a_odBoxOk 4
      ⟨1201, 1217, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_79 :
    b5art5_00a_odBoxOk 4
      ⟨1217, 1233, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_80 :
    b5art5_00a_odBoxOk 4
      ⟨1233, 1249, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_81 :
    b5art5_00a_odBoxOk 4
      ⟨1249, 1265, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_82 :
    b5art5_00a_odBoxOk 4
      ⟨1265, 1281, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_83 :
    b5art5_00a_odBoxOk 4
      ⟨1281, 1297, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_84 :
    b5art5_00a_odBoxOk 4
      ⟨1297, 1313, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_85 :
    b5art5_00a_odBoxOk 4
      ⟨1313, 1329, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_86 :
    b5art5_00a_odBoxOk 4
      ⟨1329, 1345, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_87 :
    b5art5_00a_odBoxOk 4
      ⟨1345, 1361, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_88 :
    b5art5_00a_odBoxOk 4
      ⟨1361, 1377, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_89 :
    b5art5_00a_odBoxOk 4
      ⟨1377, 1393, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_90 :
    b5art5_00a_odBoxOk 4
      ⟨1393, 1409, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_91 :
    b5art5_00a_odBoxOk 4
      ⟨1409, 1425, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_92 :
    b5art5_00a_odBoxOk 4
      ⟨1425, 1441, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_93 :
    b5art5_00a_odBoxOk 4
      ⟨1441, 1457, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_94 :
    b5art5_00a_odBoxOk 4
      ⟨1457, 1473, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_95 :
    b5art5_00a_odBoxOk 4
      ⟨1473, 1489, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_96 :
    b5art5_00a_odBoxOk 4
      ⟨1489, 1505, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_97 :
    b5art5_00a_odBoxOk 4
      ⟨1505, 1521, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_98 :
    b5art5_00a_odBoxOk 4
      ⟨1521, 1537, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_99 :
    b5art5_00a_odBoxOk 4
      ⟨1537, 1553, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_100 :
    b5art5_00a_odBoxOk 4
      ⟨1553, 1569, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_101 :
    b5art5_00a_odBoxOk 4
      ⟨1569, 1585, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_102 :
    b5art5_00a_odBoxOk 4
      ⟨1585, 1601, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_103 :
    b5art5_00a_odBoxOk 4
      ⟨1601, 1617, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_104 :
    b5art5_00a_odBoxOk 4
      ⟨1617, 1633, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_105 :
    b5art5_00a_odBoxOk 4
      ⟨1633, 1665, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_106 :
    b5art5_00a_odBoxOk 4
      ⟨1665, 1697, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_107 :
    b5art5_00a_odBoxOk 4
      ⟨1697, 1729, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_108 :
    b5art5_00a_odBoxOk 4
      ⟨1729, 1761, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_109 :
    b5art5_00a_odBoxOk 4
      ⟨1761, 1793, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_110 :
    b5art5_00a_odBoxOk 4
      ⟨1793, 1825, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_111 :
    b5art5_00a_odBoxOk 4
      ⟨1825, 1857, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_112 :
    b5art5_00a_odBoxOk 4
      ⟨1857, 1889, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_113 :
    b5art5_00a_odBoxOk 4
      ⟨1889, 1921, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_114 :
    b5art5_00a_odBoxOk 4
      ⟨1921, 1953, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_115 :
    b5art5_00a_odBoxOk 4
      ⟨1953, 1985, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_116 :
    b5art5_00a_odBoxOk 4
      ⟨1985, 2017, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_117 :
    b5art5_00a_odBoxOk 4
      ⟨2017, 2049, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_118 :
    b5art5_00a_odBoxOk 4
      ⟨2049, 2081, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_119 :
    b5art5_00a_odBoxOk 4
      ⟨2081, 2113, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_120 :
    b5art5_00a_odBoxOk 4
      ⟨2113, 2145, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_121 :
    b5art5_00a_odBoxOk 4
      ⟨2145, 2177, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_122 :
    b5art5_00a_odBoxOk 4
      ⟨2177, 2209, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_123 :
    b5art5_00a_odBoxOk 4
      ⟨2209, 2273, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_124 :
    b5art5_00a_odBoxOk 4
      ⟨2273, 2337, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_125 :
    b5art5_00a_odBoxOk 4
      ⟨2337, 2401, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_126 :
    b5art5_00a_odBoxOk 4
      ⟨2401, 2465, 128, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_127 :
    b5art5_00a_odBoxOk 4
      ⟨2465, 2529, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_128 :
    b5art5_00a_odBoxOk 4
      ⟨2529, 2593, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_129 :
    b5art5_00a_odBoxOk 4
      ⟨2593, 2657, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_130 :
    b5art5_00a_odBoxOk 4
      ⟨2657, 2721, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_131 :
    b5art5_00a_odBoxOk 4
      ⟨2721, 2785, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_132 :
    b5art5_00a_odBoxOk 4
      ⟨2785, 2849, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_133 :
    b5art5_00a_odBoxOk 4
      ⟨2849, 2913, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_134 :
    b5art5_00a_odBoxOk 4
      ⟨2913, 2977, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_135 :
    b5art5_00a_odBoxOk 4
      ⟨2977, 3041, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_136 :
    b5art5_00a_odBoxOk 4
      ⟨3041, 3105, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_137 :
    b5art5_00a_odBoxOk 4
      ⟨3105, 3169, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_138 :
    b5art5_00a_odBoxOk 4
      ⟨3169, 3233, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_139 :
    b5art5_00a_odBoxOk 4
      ⟨3233, 3297, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_140 :
    b5art5_00a_odBoxOk 4
      ⟨3297, 3425, 128, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_141 :
    b5art5_00a_odBoxOk 4
      ⟨3425, 3553, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_142 :
    b5art5_00a_odBoxOk 4
      ⟨3553, 3681, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_143 :
    b5art5_00a_odBoxOk 4
      ⟨3681, 3809, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_144 :
    b5art5_00a_odBoxOk 4
      ⟨3809, 3937, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_145 :
    b5art5_00a_odBoxOk 4
      ⟨3937, 4065, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_146 :
    b5art5_00a_odBoxOk 4
      ⟨4065, 4193, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_147 :
    b5art5_00a_odBoxOk 4
      ⟨4193, 4321, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_148 :
    b5art5_00a_odBoxOk 4
      ⟨4321, 4449, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_149 :
    b5art5_00a_odBoxOk 4
      ⟨4449, 4577, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_150 :
    b5art5_00a_odBoxOk 4
      ⟨4577, 4705, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_151 :
    b5art5_00a_odBoxOk 4
      ⟨4705, 4833, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_152 :
    b5art5_00a_odBoxOk 4
      ⟨4833, 4961, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_153 :
    b5art5_00a_odBoxOk 4
      ⟨4961, 5089, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_154 :
    b5art5_00a_odBoxOk 4
      ⟨5089, 5217, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_155 :
    b5art5_00a_odBoxOk 4
      ⟨5217, 5345, 128, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_156 :
    b5art5_00a_odBoxOk 4
      ⟨5345, 5473, 128, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_157 :
    b5art5_00a_odBoxOk 4
      ⟨5473, 5729, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_158 :
    b5art5_00a_odBoxOk 4
      ⟨11458, 11873, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_159 :
    b5art5_00a_odBoxOk 4
      ⟨11873, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00a_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00a_pPos b5art5_00a_pNeg b5art5_00a_pPosCol b5art5_00a_pNegCol
      62124 62208 165850 165935 120000 4
      48 1
      953 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00a_pPos b5art5_00a_pNeg b5art5_00a_pPosCol b5art5_00a_pNegCol
      62124 62208 165850 165935 120000 4
      48 1
      5 1 (b5art5_00a_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_59 <|
  hr
private theorem b5art5_00a_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00a_pPos b5art5_00a_pNeg b5art5_00a_pPosCol b5art5_00a_pNegCol
      62124 62208 165850 165935 120000 4
      48 1
      2113 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00a_pPos b5art5_00a_pNeg b5art5_00a_pPosCol b5art5_00a_pNegCol
      62124 62208 165850 165935 120000 4
      48 1
      953 128 (b5art5_00a_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_119 <|
  hr
private theorem b5art5_00a_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00a_pPos b5art5_00a_pNeg b5art5_00a_pPosCol b5art5_00a_pNegCol
      62124 62208 165850 165935 120000 4
      48 1
      2113 128 b5art5_00a_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00a_od4_159 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5art5_00a_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00a_pPos b5art5_00a_pNeg b5art5_00a_pPosCol b5art5_00a_pNegCol
      62124 62208 165850 165935 120000 4
      48 1
      5 1 b5art5_00a_od4_boxes = true :=
  b5art5_00a_od4_ok_s0 <|
  b5art5_00a_od4_ok_s1 <|
  b5art5_00a_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
