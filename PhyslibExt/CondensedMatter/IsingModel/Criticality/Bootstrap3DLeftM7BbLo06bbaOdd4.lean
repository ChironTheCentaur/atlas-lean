/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo06bbaCore

/-!
# Mixed Odd Chunk 4 for `[0.51425,0.515]x[1.336875,1.337813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7bblo_06bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_06bba_od4_0 :
    m7bblo_06bba_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_1 :
    m7bblo_06bba_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_2 :
    m7bblo_06bba_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_3 :
    m7bblo_06bba_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_4 :
    m7bblo_06bba_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_5 :
    m7bblo_06bba_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_6 :
    m7bblo_06bba_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_7 :
    m7bblo_06bba_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_8 :
    m7bblo_06bba_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_9 :
    m7bblo_06bba_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_10 :
    m7bblo_06bba_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_11 :
    m7bblo_06bba_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_12 :
    m7bblo_06bba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_13 :
    m7bblo_06bba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_14 :
    m7bblo_06bba_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_15 :
    m7bblo_06bba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_16 :
    m7bblo_06bba_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_17 :
    m7bblo_06bba_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_18 :
    m7bblo_06bba_odBoxOk 4
      ⟨387, 388, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_19 :
    m7bblo_06bba_odBoxOk 4
      ⟨776, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_20 :
    m7bblo_06bba_odBoxOk 4
      ⟨777, 778, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_21 :
    m7bblo_06bba_odBoxOk 4
      ⟨1556, 1557, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_22 :
    m7bblo_06bba_odBoxOk 4
      ⟨1557, 1558, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_23 :
    m7bblo_06bba_odBoxOk 4
      ⟨1558, 1559, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_24 :
    m7bblo_06bba_odBoxOk 4
      ⟨1559, 1560, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_25 :
    m7bblo_06bba_odBoxOk 4
      ⟨780, 781, 128, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_26 :
    m7bblo_06bba_odBoxOk 4
      ⟨781, 782, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_27 :
    m7bblo_06bba_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_28 :
    m7bblo_06bba_odBoxOk 4
      ⟨783, 785, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_29 :
    m7bblo_06bba_odBoxOk 4
      ⟨785, 787, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_30 :
    m7bblo_06bba_odBoxOk 4
      ⟨787, 789, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_31 :
    m7bblo_06bba_odBoxOk 4
      ⟨789, 793, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_32 :
    m7bblo_06bba_odBoxOk 4
      ⟨793, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_33 :
    m7bblo_06bba_odBoxOk 4
      ⟨797, 801, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_34 :
    m7bblo_06bba_odBoxOk 4
      ⟨801, 805, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_35 :
    m7bblo_06bba_odBoxOk 4
      ⟨805, 809, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_36 :
    m7bblo_06bba_odBoxOk 4
      ⟨809, 817, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_37 :
    m7bblo_06bba_odBoxOk 4
      ⟨817, 825, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_38 :
    m7bblo_06bba_odBoxOk 4
      ⟨825, 833, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_39 :
    m7bblo_06bba_odBoxOk 4
      ⟨833, 841, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_40 :
    m7bblo_06bba_odBoxOk 4
      ⟨841, 849, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_41 :
    m7bblo_06bba_odBoxOk 4
      ⟨849, 857, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_42 :
    m7bblo_06bba_odBoxOk 4
      ⟨857, 865, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_43 :
    m7bblo_06bba_odBoxOk 4
      ⟨865, 881, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_44 :
    m7bblo_06bba_odBoxOk 4
      ⟨881, 897, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_45 :
    m7bblo_06bba_odBoxOk 4
      ⟨897, 913, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_46 :
    m7bblo_06bba_odBoxOk 4
      ⟨913, 929, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_47 :
    m7bblo_06bba_odBoxOk 4
      ⟨929, 945, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_48 :
    m7bblo_06bba_odBoxOk 4
      ⟨945, 961, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_49 :
    m7bblo_06bba_odBoxOk 4
      ⟨961, 977, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_50 :
    m7bblo_06bba_odBoxOk 4
      ⟨977, 993, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_51 :
    m7bblo_06bba_odBoxOk 4
      ⟨993, 1009, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_52 :
    m7bblo_06bba_odBoxOk 4
      ⟨1009, 1025, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_53 :
    m7bblo_06bba_odBoxOk 4
      ⟨1025, 1041, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_54 :
    m7bblo_06bba_odBoxOk 4
      ⟨1041, 1057, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_55 :
    m7bblo_06bba_odBoxOk 4
      ⟨1057, 1073, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_56 :
    m7bblo_06bba_odBoxOk 4
      ⟨1073, 1089, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_57 :
    m7bblo_06bba_odBoxOk 4
      ⟨1089, 1105, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_58 :
    m7bblo_06bba_odBoxOk 4
      ⟨1105, 1121, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_59 :
    m7bblo_06bba_odBoxOk 4
      ⟨1121, 1137, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_60 :
    m7bblo_06bba_odBoxOk 4
      ⟨1137, 1153, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_61 :
    m7bblo_06bba_odBoxOk 4
      ⟨1153, 1169, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_62 :
    m7bblo_06bba_odBoxOk 4
      ⟨1169, 1185, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_63 :
    m7bblo_06bba_odBoxOk 4
      ⟨1185, 1201, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_64 :
    m7bblo_06bba_odBoxOk 4
      ⟨1201, 1217, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_65 :
    m7bblo_06bba_odBoxOk 4
      ⟨1217, 1233, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_66 :
    m7bblo_06bba_odBoxOk 4
      ⟨1233, 1249, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_67 :
    m7bblo_06bba_odBoxOk 4
      ⟨1249, 1265, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_68 :
    m7bblo_06bba_odBoxOk 4
      ⟨1265, 1281, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_69 :
    m7bblo_06bba_odBoxOk 4
      ⟨1281, 1297, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_70 :
    m7bblo_06bba_odBoxOk 4
      ⟨1297, 1313, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_71 :
    m7bblo_06bba_odBoxOk 4
      ⟨1313, 1329, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_72 :
    m7bblo_06bba_odBoxOk 4
      ⟨1329, 1345, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_73 :
    m7bblo_06bba_odBoxOk 4
      ⟨1345, 1361, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_74 :
    m7bblo_06bba_odBoxOk 4
      ⟨1361, 1377, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_75 :
    m7bblo_06bba_odBoxOk 4
      ⟨1377, 1393, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_76 :
    m7bblo_06bba_odBoxOk 4
      ⟨1393, 1409, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_77 :
    m7bblo_06bba_odBoxOk 4
      ⟨1409, 1425, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_78 :
    m7bblo_06bba_odBoxOk 4
      ⟨1425, 1441, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_79 :
    m7bblo_06bba_odBoxOk 4
      ⟨1441, 1457, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_80 :
    m7bblo_06bba_odBoxOk 4
      ⟨1457, 1473, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_81 :
    m7bblo_06bba_odBoxOk 4
      ⟨1473, 1489, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_82 :
    m7bblo_06bba_odBoxOk 4
      ⟨1489, 1521, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_83 :
    m7bblo_06bba_odBoxOk 4
      ⟨1521, 1553, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_84 :
    m7bblo_06bba_odBoxOk 4
      ⟨1553, 1585, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_85 :
    m7bblo_06bba_odBoxOk 4
      ⟨1585, 1617, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_86 :
    m7bblo_06bba_odBoxOk 4
      ⟨1617, 1649, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_87 :
    m7bblo_06bba_odBoxOk 4
      ⟨1649, 1681, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_88 :
    m7bblo_06bba_odBoxOk 4
      ⟨1681, 1713, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_89 :
    m7bblo_06bba_odBoxOk 4
      ⟨1713, 1745, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_90 :
    m7bblo_06bba_odBoxOk 4
      ⟨1745, 1777, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_91 :
    m7bblo_06bba_odBoxOk 4
      ⟨1777, 1809, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_92 :
    m7bblo_06bba_odBoxOk 4
      ⟨1809, 1841, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_93 :
    m7bblo_06bba_odBoxOk 4
      ⟨1841, 1873, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_94 :
    m7bblo_06bba_odBoxOk 4
      ⟨1873, 1905, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_95 :
    m7bblo_06bba_odBoxOk 4
      ⟨1905, 1969, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_96 :
    m7bblo_06bba_odBoxOk 4
      ⟨1969, 2033, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_97 :
    m7bblo_06bba_odBoxOk 4
      ⟨2033, 2097, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_98 :
    m7bblo_06bba_odBoxOk 4
      ⟨2097, 2161, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_99 :
    m7bblo_06bba_odBoxOk 4
      ⟨2161, 2225, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_100 :
    m7bblo_06bba_odBoxOk 4
      ⟨2225, 2289, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_101 :
    m7bblo_06bba_odBoxOk 4
      ⟨2289, 2353, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_102 :
    m7bblo_06bba_odBoxOk 4
      ⟨2353, 2417, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_103 :
    m7bblo_06bba_odBoxOk 4
      ⟨2417, 2481, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_104 :
    m7bblo_06bba_odBoxOk 4
      ⟨2481, 2545, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_105 :
    m7bblo_06bba_odBoxOk 4
      ⟨2545, 2609, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_106 :
    m7bblo_06bba_odBoxOk 4
      ⟨2609, 2737, 128, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_107 :
    m7bblo_06bba_odBoxOk 4
      ⟨2737, 2865, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_108 :
    m7bblo_06bba_odBoxOk 4
      ⟨2865, 2993, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_109 :
    m7bblo_06bba_odBoxOk 4
      ⟨2993, 3121, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_110 :
    m7bblo_06bba_odBoxOk 4
      ⟨3121, 3249, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_111 :
    m7bblo_06bba_odBoxOk 4
      ⟨3249, 3377, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_112 :
    m7bblo_06bba_odBoxOk 4
      ⟨3377, 3505, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_113 :
    m7bblo_06bba_odBoxOk 4
      ⟨3505, 3633, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_114 :
    m7bblo_06bba_odBoxOk 4
      ⟨3633, 3761, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_115 :
    m7bblo_06bba_odBoxOk 4
      ⟨3761, 3889, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_116 :
    m7bblo_06bba_odBoxOk 4
      ⟨3889, 4017, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_117 :
    m7bblo_06bba_odBoxOk 4
      ⟨4017, 4273, 128, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_118 :
    m7bblo_06bba_odBoxOk 4
      ⟨4273, 4529, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_119 :
    m7bblo_06bba_odBoxOk 4
      ⟨4529, 4785, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_120 :
    m7bblo_06bba_odBoxOk 4
      ⟨4785, 5041, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_121 :
    m7bblo_06bba_odBoxOk 4
      ⟨5041, 5297, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_122 :
    m7bblo_06bba_odBoxOk 4
      ⟨5297, 5553, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_123 :
    m7bblo_06bba_odBoxOk 4
      ⟨5553, 5809, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_124 :
    m7bblo_06bba_odBoxOk 4
      ⟨5809, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_06bba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06bba_pPos m7bblo_06bba_pNeg m7bblo_06bba_pPosCol m7bblo_06bba_pNegCol
      8228 8240 21390 21405 16000 4
      48 1
      1137 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06bba_pPos m7bblo_06bba_pNeg m7bblo_06bba_pPosCol m7bblo_06bba_pNegCol
      8228 8240 21390 21405 16000 4
      48 1
      5 1 (m7bblo_06bba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_59 <|
  hr
private theorem m7bblo_06bba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06bba_pPos m7bblo_06bba_pNeg m7bblo_06bba_pPosCol m7bblo_06bba_pNegCol
      8228 8240 21390 21405 16000 4
      48 1
      4785 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06bba_pPos m7bblo_06bba_pNeg m7bblo_06bba_pPosCol m7bblo_06bba_pNegCol
      8228 8240 21390 21405 16000 4
      48 1
      1137 128 (m7bblo_06bba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_119 <|
  hr
private theorem m7bblo_06bba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06bba_pPos m7bblo_06bba_pNeg m7bblo_06bba_pPosCol m7bblo_06bba_pNegCol
      8228 8240 21390 21405 16000 4
      48 1
      4785 128 m7bblo_06bba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_06bba_od4_124 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_06bba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_06bba_pPos m7bblo_06bba_pNeg m7bblo_06bba_pPosCol m7bblo_06bba_pNegCol
      8228 8240 21390 21405 16000 4
      48 1
      5 1 m7bblo_06bba_od4_boxes = true :=
  m7bblo_06bba_od4_ok_s0 <|
  m7bblo_06bba_od4_ok_s1 <|
  m7bblo_06bba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
