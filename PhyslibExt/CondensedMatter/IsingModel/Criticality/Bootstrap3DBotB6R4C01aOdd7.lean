/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C01aCore

/-!
# Mixed Odd Chunk 7 for `[0.517,0.517175]x[1.3988,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6r4c_01a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4c_01a_od7_0 :
    b6r4c_01a_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_1 :
    b6r4c_01a_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_2 :
    b6r4c_01a_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_3 :
    b6r4c_01a_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_4 :
    b6r4c_01a_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_5 :
    b6r4c_01a_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_6 :
    b6r4c_01a_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_7 :
    b6r4c_01a_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_8 :
    b6r4c_01a_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_9 :
    b6r4c_01a_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_10 :
    b6r4c_01a_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_11 :
    b6r4c_01a_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_12 :
    b6r4c_01a_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_13 :
    b6r4c_01a_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_14 :
    b6r4c_01a_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_15 :
    b6r4c_01a_odBoxOk 7
      ⟨279, 280, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_16 :
    b6r4c_01a_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_17 :
    b6r4c_01a_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_18 :
    b6r4c_01a_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_19 :
    b6r4c_01a_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_20 :
    b6r4c_01a_odBoxOk 7
      ⟨564, 565, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_21 :
    b6r4c_01a_odBoxOk 7
      ⟨565, 566, 64, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_22 :
    b6r4c_01a_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_23 :
    b6r4c_01a_odBoxOk 7
      ⟨1133, 1134, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_24 :
    b6r4c_01a_odBoxOk 7
      ⟨1134, 1135, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_25 :
    b6r4c_01a_odBoxOk 7
      ⟨1135, 1137, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_26 :
    b6r4c_01a_odBoxOk 7
      ⟨1137, 1139, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_27 :
    b6r4c_01a_odBoxOk 7
      ⟨1139, 1141, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_28 :
    b6r4c_01a_odBoxOk 7
      ⟨1141, 1143, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_29 :
    b6r4c_01a_odBoxOk 7
      ⟨1143, 1145, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_30 :
    b6r4c_01a_odBoxOk 7
      ⟨1145, 1149, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_31 :
    b6r4c_01a_odBoxOk 7
      ⟨1149, 1153, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_32 :
    b6r4c_01a_odBoxOk 7
      ⟨1153, 1157, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_33 :
    b6r4c_01a_odBoxOk 7
      ⟨1157, 1161, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_34 :
    b6r4c_01a_odBoxOk 7
      ⟨1161, 1165, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_35 :
    b6r4c_01a_odBoxOk 7
      ⟨1165, 1169, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_36 :
    b6r4c_01a_odBoxOk 7
      ⟨1169, 1177, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_37 :
    b6r4c_01a_odBoxOk 7
      ⟨1177, 1185, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_38 :
    b6r4c_01a_odBoxOk 7
      ⟨1185, 1193, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_39 :
    b6r4c_01a_odBoxOk 7
      ⟨1193, 1201, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_40 :
    b6r4c_01a_odBoxOk 7
      ⟨1201, 1209, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_41 :
    b6r4c_01a_odBoxOk 7
      ⟨1209, 1217, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_42 :
    b6r4c_01a_odBoxOk 7
      ⟨1217, 1225, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_43 :
    b6r4c_01a_odBoxOk 7
      ⟨1225, 1233, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_44 :
    b6r4c_01a_odBoxOk 7
      ⟨1233, 1249, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_45 :
    b6r4c_01a_odBoxOk 7
      ⟨1249, 1265, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_46 :
    b6r4c_01a_odBoxOk 7
      ⟨1265, 1281, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_47 :
    b6r4c_01a_odBoxOk 7
      ⟨1281, 1297, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_48 :
    b6r4c_01a_odBoxOk 7
      ⟨1297, 1313, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_49 :
    b6r4c_01a_odBoxOk 7
      ⟨1313, 1329, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_50 :
    b6r4c_01a_odBoxOk 7
      ⟨1329, 1345, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_51 :
    b6r4c_01a_odBoxOk 7
      ⟨1345, 1361, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_52 :
    b6r4c_01a_odBoxOk 7
      ⟨1361, 1377, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_53 :
    b6r4c_01a_odBoxOk 7
      ⟨1377, 1393, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_54 :
    b6r4c_01a_odBoxOk 7
      ⟨1393, 1409, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_55 :
    b6r4c_01a_odBoxOk 7
      ⟨1409, 1425, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_56 :
    b6r4c_01a_odBoxOk 7
      ⟨1425, 1457, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_57 :
    b6r4c_01a_odBoxOk 7
      ⟨1457, 1489, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_58 :
    b6r4c_01a_odBoxOk 7
      ⟨1489, 1521, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_59 :
    b6r4c_01a_odBoxOk 7
      ⟨1521, 1553, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_60 :
    b6r4c_01a_odBoxOk 7
      ⟨1553, 1585, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_61 :
    b6r4c_01a_odBoxOk 7
      ⟨1585, 1617, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_62 :
    b6r4c_01a_odBoxOk 7
      ⟨1617, 1649, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_63 :
    b6r4c_01a_odBoxOk 7
      ⟨1649, 1681, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_64 :
    b6r4c_01a_odBoxOk 7
      ⟨1681, 1713, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_65 :
    b6r4c_01a_odBoxOk 7
      ⟨1713, 1745, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_66 :
    b6r4c_01a_odBoxOk 7
      ⟨1745, 1777, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_67 :
    b6r4c_01a_odBoxOk 7
      ⟨1777, 1809, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_68 :
    b6r4c_01a_odBoxOk 7
      ⟨1809, 1841, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_69 :
    b6r4c_01a_odBoxOk 7
      ⟨1841, 1873, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_70 :
    b6r4c_01a_odBoxOk 7
      ⟨1873, 1905, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_71 :
    b6r4c_01a_odBoxOk 7
      ⟨1905, 1937, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_72 :
    b6r4c_01a_odBoxOk 7
      ⟨1937, 1969, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_73 :
    b6r4c_01a_odBoxOk 7
      ⟨1969, 2001, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_74 :
    b6r4c_01a_odBoxOk 7
      ⟨2001, 2033, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_75 :
    b6r4c_01a_odBoxOk 7
      ⟨2033, 2065, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_76 :
    b6r4c_01a_odBoxOk 7
      ⟨2065, 2097, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_77 :
    b6r4c_01a_odBoxOk 7
      ⟨2097, 2161, 128, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_78 :
    b6r4c_01a_odBoxOk 7
      ⟨2161, 2225, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_79 :
    b6r4c_01a_odBoxOk 7
      ⟨2225, 2289, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_80 :
    b6r4c_01a_odBoxOk 7
      ⟨2289, 2353, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_81 :
    b6r4c_01a_odBoxOk 7
      ⟨2353, 2417, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_82 :
    b6r4c_01a_odBoxOk 7
      ⟨2417, 2481, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_83 :
    b6r4c_01a_odBoxOk 7
      ⟨2481, 2545, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_84 :
    b6r4c_01a_odBoxOk 7
      ⟨2545, 2609, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_85 :
    b6r4c_01a_odBoxOk 7
      ⟨2609, 2673, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_86 :
    b6r4c_01a_odBoxOk 7
      ⟨2673, 2737, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_87 :
    b6r4c_01a_odBoxOk 7
      ⟨2737, 2801, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_88 :
    b6r4c_01a_odBoxOk 7
      ⟨2801, 2865, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_89 :
    b6r4c_01a_odBoxOk 7
      ⟨2865, 2929, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_90 :
    b6r4c_01a_odBoxOk 7
      ⟨2929, 2993, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_91 :
    b6r4c_01a_odBoxOk 7
      ⟨2993, 3057, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_92 :
    b6r4c_01a_odBoxOk 7
      ⟨3057, 3121, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_93 :
    b6r4c_01a_odBoxOk 7
      ⟨3121, 3185, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_94 :
    b6r4c_01a_odBoxOk 7
      ⟨3185, 3249, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_95 :
    b6r4c_01a_odBoxOk 7
      ⟨3249, 3313, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_96 :
    b6r4c_01a_odBoxOk 7
      ⟨3313, 3377, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_97 :
    b6r4c_01a_odBoxOk 7
      ⟨3377, 3505, 128, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_98 :
    b6r4c_01a_odBoxOk 7
      ⟨3505, 3633, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_99 :
    b6r4c_01a_odBoxOk 7
      ⟨3633, 3761, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_100 :
    b6r4c_01a_odBoxOk 7
      ⟨3761, 3889, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_101 :
    b6r4c_01a_odBoxOk 7
      ⟨3889, 4017, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_102 :
    b6r4c_01a_odBoxOk 7
      ⟨4017, 4145, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_103 :
    b6r4c_01a_odBoxOk 7
      ⟨4145, 4273, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_104 :
    b6r4c_01a_odBoxOk 7
      ⟨4273, 4401, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_105 :
    b6r4c_01a_odBoxOk 7
      ⟨4401, 4529, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_106 :
    b6r4c_01a_odBoxOk 7
      ⟨4529, 4657, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_107 :
    b6r4c_01a_odBoxOk 7
      ⟨4657, 4785, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_108 :
    b6r4c_01a_odBoxOk 7
      ⟨4785, 4913, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_109 :
    b6r4c_01a_odBoxOk 7
      ⟨4913, 5041, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_110 :
    b6r4c_01a_odBoxOk 7
      ⟨5041, 5169, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_111 :
    b6r4c_01a_odBoxOk 7
      ⟨5169, 5297, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_112 :
    b6r4c_01a_odBoxOk 7
      ⟨5297, 5425, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_113 :
    b6r4c_01a_odBoxOk 7
      ⟨5425, 5553, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_114 :
    b6r4c_01a_odBoxOk 7
      ⟨5553, 5681, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_115 :
    b6r4c_01a_odBoxOk 7
      ⟨5681, 5937, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_116 :
    b6r4c_01a_odBoxOk 7
      ⟨5937, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_01a_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01a_pPos b6r4c_01a_pNeg b6r4c_01a_pPosCol b6r4c_01a_pNegCol
      20680 20687 55952 55960 40000 7
      48 1
      1553 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01a_pPos b6r4c_01a_pNeg b6r4c_01a_pPosCol b6r4c_01a_pNegCol
      20680 20687 55952 55960 40000 7
      48 1
      8 1 (b6r4c_01a_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_59 <|
  hr
private theorem b6r4c_01a_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01a_pPos b6r4c_01a_pNeg b6r4c_01a_pPosCol b6r4c_01a_pNegCol
      20680 20687 55952 55960 40000 7
      48 1
      1553 128 b6r4c_01a_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_01a_od7_116 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4c_01a_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_01a_pPos b6r4c_01a_pNeg b6r4c_01a_pPosCol b6r4c_01a_pNegCol
      20680 20687 55952 55960 40000 7
      48 1
      8 1 b6r4c_01a_od7_boxes = true :=
  b6r4c_01a_od7_ok_s0 <|
  b6r4c_01a_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
