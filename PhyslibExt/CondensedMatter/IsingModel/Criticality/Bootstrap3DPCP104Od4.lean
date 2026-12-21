/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP104Core

/-!
# Parent Odd Continuum Chunk 4 for `[64/125,1027/2000]x[2157/1600,1083/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp104_od4_s0_0 :
    pcp104_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_1 :
    pcp104_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_2 :
    pcp104_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_3 :
    pcp104_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_4 :
    pcp104_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_5 :
    pcp104_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_6 :
    pcp104_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_7 :
    pcp104_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_8 :
    pcp104_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_9 :
    pcp104_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_10 :
    pcp104_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_11 :
    pcp104_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_12 :
    pcp104_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_13 :
    pcp104_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_14 :
    pcp104_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_15 :
    pcp104_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_16 :
    pcp104_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_17 :
    pcp104_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_18 :
    pcp104_odBoxOk 4
      ⟨387, 388, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_19 :
    pcp104_odBoxOk 4
      ⟨776, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_20 :
    pcp104_odBoxOk 4
      ⟨777, 778, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_21 :
    pcp104_odBoxOk 4
      ⟨778, 779, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_22 :
    pcp104_odBoxOk 4
      ⟨779, 780, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_23 :
    pcp104_odBoxOk 4
      ⟨780, 781, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_24 :
    pcp104_odBoxOk 4
      ⟨781, 783, 128, 42, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_25 :
    pcp104_odBoxOk 4
      ⟨783, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_26 :
    pcp104_odBoxOk 4
      ⟨785, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_27 :
    pcp104_odBoxOk 4
      ⟨787, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_28 :
    pcp104_odBoxOk 4
      ⟨789, 793, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_29 :
    pcp104_odBoxOk 4
      ⟨793, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_30 :
    pcp104_odBoxOk 4
      ⟨797, 801, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_31 :
    pcp104_odBoxOk 4
      ⟨801, 805, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_32 :
    pcp104_odBoxOk 4
      ⟨805, 809, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_33 :
    pcp104_odBoxOk 4
      ⟨809, 817, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_34 :
    pcp104_odBoxOk 4
      ⟨817, 825, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_35 :
    pcp104_odBoxOk 4
      ⟨825, 833, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_36 :
    pcp104_odBoxOk 4
      ⟨833, 841, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_37 :
    pcp104_odBoxOk 4
      ⟨841, 849, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_38 :
    pcp104_odBoxOk 4
      ⟨849, 857, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_39 :
    pcp104_odBoxOk 4
      ⟨857, 865, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_40 :
    pcp104_odBoxOk 4
      ⟨865, 881, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_41 :
    pcp104_odBoxOk 4
      ⟨881, 897, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_42 :
    pcp104_odBoxOk 4
      ⟨897, 913, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_43 :
    pcp104_odBoxOk 4
      ⟨913, 929, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_44 :
    pcp104_odBoxOk 4
      ⟨929, 945, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_45 :
    pcp104_odBoxOk 4
      ⟨945, 961, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_46 :
    pcp104_odBoxOk 4
      ⟨961, 977, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_47 :
    pcp104_odBoxOk 4
      ⟨977, 993, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_48 :
    pcp104_odBoxOk 4
      ⟨993, 1009, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_49 :
    pcp104_odBoxOk 4
      ⟨1009, 1025, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_50 :
    pcp104_odBoxOk 4
      ⟨1025, 1041, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_51 :
    pcp104_odBoxOk 4
      ⟨1041, 1057, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_52 :
    pcp104_odBoxOk 4
      ⟨1057, 1073, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_53 :
    pcp104_odBoxOk 4
      ⟨1073, 1089, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_54 :
    pcp104_odBoxOk 4
      ⟨1089, 1105, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_55 :
    pcp104_odBoxOk 4
      ⟨1105, 1121, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_56 :
    pcp104_odBoxOk 4
      ⟨1121, 1137, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_57 :
    pcp104_odBoxOk 4
      ⟨1137, 1153, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_58 :
    pcp104_odBoxOk 4
      ⟨1153, 1169, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_59 :
    pcp104_odBoxOk 4
      ⟨1169, 1185, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_60 :
    pcp104_odBoxOk 4
      ⟨1185, 1201, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_61 :
    pcp104_odBoxOk 4
      ⟨1201, 1217, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_62 :
    pcp104_odBoxOk 4
      ⟨1217, 1233, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_63 :
    pcp104_odBoxOk 4
      ⟨1233, 1249, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_64 :
    pcp104_odBoxOk 4
      ⟨1249, 1265, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_65 :
    pcp104_odBoxOk 4
      ⟨1265, 1281, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_66 :
    pcp104_odBoxOk 4
      ⟨1281, 1297, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_67 :
    pcp104_odBoxOk 4
      ⟨1297, 1313, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_68 :
    pcp104_odBoxOk 4
      ⟨1313, 1329, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_69 :
    pcp104_odBoxOk 4
      ⟨1329, 1345, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_70 :
    pcp104_odBoxOk 4
      ⟨1345, 1361, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_71 :
    pcp104_odBoxOk 4
      ⟨1361, 1377, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_72 :
    pcp104_odBoxOk 4
      ⟨1377, 1393, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_73 :
    pcp104_odBoxOk 4
      ⟨1393, 1409, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_74 :
    pcp104_odBoxOk 4
      ⟨1409, 1425, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_75 :
    pcp104_odBoxOk 4
      ⟨1425, 1441, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_76 :
    pcp104_odBoxOk 4
      ⟨1441, 1457, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_77 :
    pcp104_odBoxOk 4
      ⟨1457, 1473, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_78 :
    pcp104_odBoxOk 4
      ⟨1473, 1489, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_79 :
    pcp104_odBoxOk 4
      ⟨1489, 1521, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_80 :
    pcp104_odBoxOk 4
      ⟨1521, 1553, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_81 :
    pcp104_odBoxOk 4
      ⟨1553, 1585, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_82 :
    pcp104_odBoxOk 4
      ⟨1585, 1617, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_83 :
    pcp104_odBoxOk 4
      ⟨1617, 1649, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_84 :
    pcp104_odBoxOk 4
      ⟨1649, 1681, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_85 :
    pcp104_odBoxOk 4
      ⟨1681, 1713, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_86 :
    pcp104_odBoxOk 4
      ⟨1713, 1745, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_87 :
    pcp104_odBoxOk 4
      ⟨1745, 1777, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_88 :
    pcp104_odBoxOk 4
      ⟨1777, 1809, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_89 :
    pcp104_odBoxOk 4
      ⟨1809, 1841, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_90 :
    pcp104_odBoxOk 4
      ⟨1841, 1873, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_91 :
    pcp104_odBoxOk 4
      ⟨1873, 1905, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_92 :
    pcp104_odBoxOk 4
      ⟨1905, 1969, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_93 :
    pcp104_odBoxOk 4
      ⟨1969, 2033, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_94 :
    pcp104_odBoxOk 4
      ⟨2033, 2097, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_95 :
    pcp104_odBoxOk 4
      ⟨2097, 2161, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_96 :
    pcp104_odBoxOk 4
      ⟨2161, 2225, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_97 :
    pcp104_odBoxOk 4
      ⟨2225, 2289, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_98 :
    pcp104_odBoxOk 4
      ⟨2289, 2353, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_99 :
    pcp104_odBoxOk 4
      ⟨2353, 2417, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_100 :
    pcp104_odBoxOk 4
      ⟨2417, 2481, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_101 :
    pcp104_odBoxOk 4
      ⟨2481, 2545, 128, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_102 :
    pcp104_odBoxOk 4
      ⟨2545, 2609, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_103 :
    pcp104_odBoxOk 4
      ⟨2609, 2673, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_104 :
    pcp104_odBoxOk 4
      ⟨2673, 2801, 128, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_105 :
    pcp104_odBoxOk 4
      ⟨2801, 2929, 128, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_106 :
    pcp104_odBoxOk 4
      ⟨2929, 3057, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_107 :
    pcp104_odBoxOk 4
      ⟨3057, 3185, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_108 :
    pcp104_odBoxOk 4
      ⟨3185, 3313, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_109 :
    pcp104_odBoxOk 4
      ⟨3313, 3441, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_110 :
    pcp104_odBoxOk 4
      ⟨3441, 3569, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_111 :
    pcp104_odBoxOk 4
      ⟨3569, 3697, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_112 :
    pcp104_odBoxOk 4
      ⟨3697, 3825, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_113 :
    pcp104_odBoxOk 4
      ⟨3825, 3953, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_114 :
    pcp104_odBoxOk 4
      ⟨3953, 4081, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_115 :
    pcp104_odBoxOk 4
      ⟨4081, 4337, 128, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_116 :
    pcp104_odBoxOk 4
      ⟨4337, 4593, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_117 :
    pcp104_odBoxOk 4
      ⟨4593, 4849, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_118 :
    pcp104_odBoxOk 4
      ⟨4849, 5105, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_119 :
    pcp104_odBoxOk 4
      ⟨5105, 5361, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_120 :
    pcp104_odBoxOk 4
      ⟨5361, 5617, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_121 :
    pcp104_odBoxOk 4
      ⟨5617, 5873, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp104_od4_s0_122 :
    pcp104_odBoxOk 4
      ⟨5873, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp104_od4_s0_boxes_c0 : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 4, true⟩, ⟨41, 42, 8, 43, 11, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 11, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 10, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 10, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 11, 1, false⟩, ⟨191, 192, 32, 43, 13, 1, false⟩,
   ⟨384, 385, 64, 42, 12, 1, false⟩, ⟨385, 386, 64, 42, 12, 1, false⟩,
   ⟨386, 387, 64, 42, 13, 1, false⟩, ⟨387, 388, 64, 42, 14, 1, false⟩,
   ⟨776, 777, 128, 42, 13, 1, false⟩, ⟨777, 778, 128, 42, 14, 1, false⟩,
   ⟨778, 779, 128, 42, 14, 1, false⟩, ⟨779, 780, 128, 42, 14, 1, false⟩,
   ⟨780, 781, 128, 42, 14, 1, false⟩, ⟨781, 783, 128, 42, 17, 1, false⟩,
   ⟨783, 785, 128, 42, 13, 1, false⟩, ⟨785, 787, 128, 42, 13, 1, false⟩,
   ⟨787, 789, 128, 42, 12, 1, false⟩, ⟨789, 793, 128, 42, 13, 1, false⟩,
   ⟨793, 797, 128, 42, 11, 1, false⟩, ⟨797, 801, 128, 42, 11, 1, false⟩,
   ⟨801, 805, 128, 42, 10, 1, false⟩, ⟨805, 809, 128, 42, 10, 1, false⟩,
   ⟨809, 817, 128, 42, 11, 1, false⟩, ⟨817, 825, 128, 42, 10, 1, false⟩,
   ⟨825, 833, 128, 42, 9, 1, false⟩, ⟨833, 841, 128, 42, 9, 1, false⟩,
   ⟨841, 849, 128, 42, 9, 1, false⟩, ⟨849, 857, 128, 42, 8, 1, false⟩,
   ⟨857, 865, 128, 42, 8, 1, false⟩, ⟨865, 881, 128, 42, 11, 1, false⟩,
   ⟨881, 897, 128, 42, 9, 1, false⟩, ⟨897, 913, 128, 41, 9, 1, false⟩,
   ⟨913, 929, 128, 41, 8, 1, false⟩, ⟨929, 945, 128, 41, 8, 1, false⟩,
   ⟨945, 961, 128, 41, 7, 1, false⟩, ⟨961, 977, 128, 41, 7, 1, false⟩,
   ⟨977, 993, 128, 41, 7, 1, false⟩, ⟨993, 1009, 128, 41, 7, 1, false⟩,
   ⟨1009, 1025, 128, 41, 7, 1, false⟩, ⟨1025, 1041, 128, 40, 7, 1, false⟩,
   ⟨1041, 1057, 128, 40, 7, 1, false⟩, ⟨1057, 1073, 128, 40, 7, 1, false⟩,
   ⟨1073, 1089, 128, 40, 7, 1, false⟩, ⟨1089, 1105, 128, 40, 7, 1, false⟩,
   ⟨1105, 1121, 128, 40, 7, 1, false⟩, ⟨1121, 1137, 128, 40, 7, 1, false⟩,
   ⟨1137, 1153, 128, 40, 7, 1, false⟩, ⟨1153, 1169, 128, 39, 7, 1, false⟩,
   ⟨1169, 1185, 128, 39, 7, 1, false⟩]
def pcp104_od4_s0_boxes_c1 : List OddFastBox :=
  [⟨1185, 1201, 128, 39, 7, 1, false⟩, ⟨1201, 1217, 128, 39, 7, 1, false⟩,
   ⟨1217, 1233, 128, 39, 7, 1, false⟩, ⟨1233, 1249, 128, 39, 7, 1, false⟩,
   ⟨1249, 1265, 128, 39, 7, 1, false⟩, ⟨1265, 1281, 128, 39, 7, 1, false⟩,
   ⟨1281, 1297, 128, 38, 7, 1, false⟩, ⟨1297, 1313, 128, 38, 7, 1, false⟩,
   ⟨1313, 1329, 128, 38, 7, 1, false⟩, ⟨1329, 1345, 128, 38, 7, 1, false⟩,
   ⟨1345, 1361, 128, 38, 6, 1, false⟩, ⟨1361, 1377, 128, 38, 6, 1, false⟩,
   ⟨1377, 1393, 128, 38, 6, 1, false⟩, ⟨1393, 1409, 128, 38, 6, 1, false⟩,
   ⟨1409, 1425, 128, 37, 6, 1, false⟩, ⟨1425, 1441, 128, 37, 6, 1, false⟩,
   ⟨1441, 1457, 128, 37, 6, 1, false⟩, ⟨1457, 1473, 128, 37, 6, 1, false⟩,
   ⟨1473, 1489, 128, 37, 6, 1, false⟩, ⟨1489, 1521, 128, 37, 9, 1, false⟩,
   ⟨1521, 1553, 128, 37, 7, 1, false⟩, ⟨1553, 1585, 128, 36, 7, 1, false⟩,
   ⟨1585, 1617, 128, 36, 7, 1, false⟩, ⟨1617, 1649, 128, 36, 6, 1, false⟩,
   ⟨1649, 1681, 128, 36, 6, 1, false⟩, ⟨1681, 1713, 128, 35, 6, 1, false⟩,
   ⟨1713, 1745, 128, 35, 5, 1, false⟩, ⟨1745, 1777, 128, 35, 5, 1, false⟩,
   ⟨1777, 1809, 128, 35, 5, 1, false⟩, ⟨1809, 1841, 128, 34, 5, 1, false⟩,
   ⟨1841, 1873, 128, 34, 5, 1, false⟩, ⟨1873, 1905, 128, 34, 5, 1, false⟩,
   ⟨1905, 1969, 128, 34, 8, 1, false⟩, ⟨1969, 2033, 128, 33, 6, 1, false⟩,
   ⟨2033, 2097, 128, 33, 6, 1, false⟩, ⟨2097, 2161, 128, 32, 5, 1, false⟩,
   ⟨2161, 2225, 128, 32, 5, 1, false⟩, ⟨2225, 2289, 128, 31, 5, 1, false⟩,
   ⟨2289, 2353, 128, 31, 5, 1, false⟩, ⟨2353, 2417, 128, 30, 5, 1, false⟩,
   ⟨2417, 2481, 128, 30, 5, 1, false⟩, ⟨2481, 2545, 128, 29, 4, 1, false⟩,
   ⟨2545, 2609, 128, 29, 5, 0, false⟩, ⟨2609, 2673, 128, 28, 5, 0, false⟩,
   ⟨2673, 2801, 128, 28, 6, 1, false⟩, ⟨2801, 2929, 128, 27, 5, 1, false⟩,
   ⟨2929, 3057, 128, 26, 6, 0, false⟩, ⟨3057, 3185, 128, 25, 5, 0, false⟩,
   ⟨3185, 3313, 128, 24, 5, 0, false⟩, ⟨3313, 3441, 128, 23, 5, 0, false⟩,
   ⟨3441, 3569, 128, 22, 5, 0, false⟩, ⟨3569, 3697, 128, 21, 4, 0, false⟩,
   ⟨3697, 3825, 128, 20, 4, 0, false⟩, ⟨3825, 3953, 128, 19, 4, 0, false⟩,
   ⟨3953, 4081, 128, 18, 4, 0, false⟩, ⟨4081, 4337, 128, 17, 6, 1, false⟩,
   ⟨4337, 4593, 128, 15, 5, 0, false⟩, ⟨4593, 4849, 128, 13, 5, 0, false⟩,
   ⟨4849, 5105, 128, 11, 5, 0, false⟩, ⟨5105, 5361, 128, 9, 5, 0, false⟩]
def pcp104_od4_s0_boxes_c2 : List OddFastBox :=
  [⟨5361, 5617, 128, 7, 4, 0, false⟩, ⟨5617, 5873, 128, 5, 4, 0, false⟩,
   ⟨5873, 6144, 128, 3, 3, 0, false⟩]
def pcp104_od4_s0_boxes : List OddFastBox :=
  pcp104_od4_s0_boxes_c0 ++ pcp104_od4_s0_boxes_c1 ++ pcp104_od4_s0_boxes_c2
private theorem pcp104_od4_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp104_pPos pcp104_pNeg pcp104_pPosCol pcp104_pNegCol
      4096 4108 10785 10830 8000 4 48 1 6144 128
      1185 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp104_pPos pcp104_pNeg pcp104_pPosCol pcp104_pNegCol
      4096 4108 10785 10830 8000 4 48 1 6144 128
      40 8 (pcp104_od4_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_59 <|
  hr
private theorem pcp104_od4_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp104_pPos pcp104_pNeg pcp104_pPosCol pcp104_pNegCol
      4096 4108 10785 10830 8000 4 48 1 6144 128
      5361 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp104_pPos pcp104_pNeg pcp104_pPosCol pcp104_pNegCol
      4096 4108 10785 10830 8000 4 48 1 6144 128
      1185 128 (pcp104_od4_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_119 <|
  hr
private theorem pcp104_od4_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp104_pPos pcp104_pNeg pcp104_pPosCol pcp104_pNegCol
      4096 4108 10785 10830 8000 4 48 1 6144 128
      5361 128 pcp104_od4_s0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp104_od4_s0_122 <|
  checkOddSegFast_nil (by decide)
theorem pcp104_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp104_pPos pcp104_pNeg pcp104_pPosCol pcp104_pNegCol
      4096 4108 10785 10830 8000 4 48 1 6144 128
      40 8 pcp104_od4_s0_boxes = true :=
  pcp104_od4_s0_ok_s0 <|
  pcp104_od4_s0_ok_s1 <|
  pcp104_od4_s0_ok_last

theorem pcp104_od4_s0 :
    OnRect 4096 4108 10785 10830 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp104_alpha 48 1 4
        40 8 6144 128) :=
  pcp104_oddSeg 4 40 8 (by decide) 6144 128 (by decide)
    pcp104_od4_s0_boxes rfl pcp104_od4_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
