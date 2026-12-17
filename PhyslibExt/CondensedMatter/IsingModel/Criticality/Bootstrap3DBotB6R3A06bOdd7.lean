/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A06bCore

/-!
# Mixed Odd Chunk 7 for `[0.517525,0.5177]x[1.3985,1.39875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6r3a_06b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_06b_od7_0 :
    b6r3a_06b_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_1 :
    b6r3a_06b_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_2 :
    b6r3a_06b_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_3 :
    b6r3a_06b_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_4 :
    b6r3a_06b_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_5 :
    b6r3a_06b_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_6 :
    b6r3a_06b_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_7 :
    b6r3a_06b_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_8 :
    b6r3a_06b_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_9 :
    b6r3a_06b_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_10 :
    b6r3a_06b_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_11 :
    b6r3a_06b_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_12 :
    b6r3a_06b_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_13 :
    b6r3a_06b_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_14 :
    b6r3a_06b_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_15 :
    b6r3a_06b_odBoxOk 7
      ⟨279, 280, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_16 :
    b6r3a_06b_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_17 :
    b6r3a_06b_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_18 :
    b6r3a_06b_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_19 :
    b6r3a_06b_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_20 :
    b6r3a_06b_odBoxOk 7
      ⟨1128, 1129, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_21 :
    b6r3a_06b_odBoxOk 7
      ⟨1129, 1130, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_22 :
    b6r3a_06b_odBoxOk 7
      ⟨1130, 1131, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_23 :
    b6r3a_06b_odBoxOk 7
      ⟨1131, 1132, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_24 :
    b6r3a_06b_odBoxOk 7
      ⟨1132, 1133, 128, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_25 :
    b6r3a_06b_odBoxOk 7
      ⟨2266, 2267, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_26 :
    b6r3a_06b_odBoxOk 7
      ⟨2267, 2268, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_27 :
    b6r3a_06b_odBoxOk 7
      ⟨2268, 2269, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_28 :
    b6r3a_06b_odBoxOk 7
      ⟨2269, 2270, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_29 :
    b6r3a_06b_odBoxOk 7
      ⟨2270, 2271, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_30 :
    b6r3a_06b_odBoxOk 7
      ⟨2271, 2272, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_31 :
    b6r3a_06b_odBoxOk 7
      ⟨1136, 1137, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_32 :
    b6r3a_06b_odBoxOk 7
      ⟨1137, 1138, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_33 :
    b6r3a_06b_odBoxOk 7
      ⟨1138, 1139, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_34 :
    b6r3a_06b_odBoxOk 7
      ⟨1139, 1141, 128, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_35 :
    b6r3a_06b_odBoxOk 7
      ⟨1141, 1143, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_36 :
    b6r3a_06b_odBoxOk 7
      ⟨1143, 1145, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_37 :
    b6r3a_06b_odBoxOk 7
      ⟨1145, 1147, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_38 :
    b6r3a_06b_odBoxOk 7
      ⟨1147, 1149, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_39 :
    b6r3a_06b_odBoxOk 7
      ⟨1149, 1153, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_40 :
    b6r3a_06b_odBoxOk 7
      ⟨1153, 1157, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_41 :
    b6r3a_06b_odBoxOk 7
      ⟨1157, 1161, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_42 :
    b6r3a_06b_odBoxOk 7
      ⟨1161, 1165, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_43 :
    b6r3a_06b_odBoxOk 7
      ⟨1165, 1169, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_44 :
    b6r3a_06b_odBoxOk 7
      ⟨1169, 1173, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_45 :
    b6r3a_06b_odBoxOk 7
      ⟨1173, 1181, 128, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_46 :
    b6r3a_06b_odBoxOk 7
      ⟨1181, 1189, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_47 :
    b6r3a_06b_odBoxOk 7
      ⟨1189, 1197, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_48 :
    b6r3a_06b_odBoxOk 7
      ⟨1197, 1205, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_49 :
    b6r3a_06b_odBoxOk 7
      ⟨1205, 1213, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_50 :
    b6r3a_06b_odBoxOk 7
      ⟨1213, 1221, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_51 :
    b6r3a_06b_odBoxOk 7
      ⟨1221, 1229, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_52 :
    b6r3a_06b_odBoxOk 7
      ⟨1229, 1237, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_53 :
    b6r3a_06b_odBoxOk 7
      ⟨1237, 1245, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_54 :
    b6r3a_06b_odBoxOk 7
      ⟨1245, 1261, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_55 :
    b6r3a_06b_odBoxOk 7
      ⟨1261, 1277, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_56 :
    b6r3a_06b_odBoxOk 7
      ⟨1277, 1293, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_57 :
    b6r3a_06b_odBoxOk 7
      ⟨1293, 1309, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_58 :
    b6r3a_06b_odBoxOk 7
      ⟨1309, 1325, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_59 :
    b6r3a_06b_odBoxOk 7
      ⟨1325, 1341, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_60 :
    b6r3a_06b_odBoxOk 7
      ⟨1341, 1357, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_61 :
    b6r3a_06b_odBoxOk 7
      ⟨1357, 1373, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_62 :
    b6r3a_06b_odBoxOk 7
      ⟨1373, 1389, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_63 :
    b6r3a_06b_odBoxOk 7
      ⟨1389, 1405, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_64 :
    b6r3a_06b_odBoxOk 7
      ⟨1405, 1421, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_65 :
    b6r3a_06b_odBoxOk 7
      ⟨1421, 1437, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_66 :
    b6r3a_06b_odBoxOk 7
      ⟨1437, 1453, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_67 :
    b6r3a_06b_odBoxOk 7
      ⟨1453, 1469, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_68 :
    b6r3a_06b_odBoxOk 7
      ⟨1469, 1485, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_69 :
    b6r3a_06b_odBoxOk 7
      ⟨1485, 1501, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_70 :
    b6r3a_06b_odBoxOk 7
      ⟨1501, 1533, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_71 :
    b6r3a_06b_odBoxOk 7
      ⟨1533, 1565, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_72 :
    b6r3a_06b_odBoxOk 7
      ⟨1565, 1597, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_73 :
    b6r3a_06b_odBoxOk 7
      ⟨1597, 1629, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_74 :
    b6r3a_06b_odBoxOk 7
      ⟨1629, 1661, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_75 :
    b6r3a_06b_odBoxOk 7
      ⟨1661, 1693, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_76 :
    b6r3a_06b_odBoxOk 7
      ⟨1693, 1725, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_77 :
    b6r3a_06b_odBoxOk 7
      ⟨1725, 1757, 128, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_78 :
    b6r3a_06b_odBoxOk 7
      ⟨1757, 1789, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_79 :
    b6r3a_06b_odBoxOk 7
      ⟨1789, 1821, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_80 :
    b6r3a_06b_odBoxOk 7
      ⟨1821, 1853, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_81 :
    b6r3a_06b_odBoxOk 7
      ⟨1853, 1885, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_82 :
    b6r3a_06b_odBoxOk 7
      ⟨1885, 1917, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_83 :
    b6r3a_06b_odBoxOk 7
      ⟨1917, 1949, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_84 :
    b6r3a_06b_odBoxOk 7
      ⟨1949, 1981, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_85 :
    b6r3a_06b_odBoxOk 7
      ⟨1981, 2013, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_86 :
    b6r3a_06b_odBoxOk 7
      ⟨2013, 2045, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_87 :
    b6r3a_06b_odBoxOk 7
      ⟨2045, 2077, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_88 :
    b6r3a_06b_odBoxOk 7
      ⟨2077, 2109, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_89 :
    b6r3a_06b_odBoxOk 7
      ⟨2109, 2141, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_90 :
    b6r3a_06b_odBoxOk 7
      ⟨2141, 2173, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_91 :
    b6r3a_06b_odBoxOk 7
      ⟨2173, 2205, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_92 :
    b6r3a_06b_odBoxOk 7
      ⟨2205, 2237, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_93 :
    b6r3a_06b_odBoxOk 7
      ⟨2237, 2269, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_94 :
    b6r3a_06b_odBoxOk 7
      ⟨2269, 2301, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_95 :
    b6r3a_06b_odBoxOk 7
      ⟨2301, 2333, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_96 :
    b6r3a_06b_odBoxOk 7
      ⟨2333, 2365, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_97 :
    b6r3a_06b_odBoxOk 7
      ⟨2365, 2397, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_98 :
    b6r3a_06b_odBoxOk 7
      ⟨2397, 2461, 128, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_99 :
    b6r3a_06b_odBoxOk 7
      ⟨2461, 2525, 128, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_100 :
    b6r3a_06b_odBoxOk 7
      ⟨2525, 2589, 128, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_101 :
    b6r3a_06b_odBoxOk 7
      ⟨2589, 2653, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_102 :
    b6r3a_06b_odBoxOk 7
      ⟨2653, 2717, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_103 :
    b6r3a_06b_odBoxOk 7
      ⟨2717, 2781, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_104 :
    b6r3a_06b_odBoxOk 7
      ⟨2781, 2845, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_105 :
    b6r3a_06b_odBoxOk 7
      ⟨2845, 2909, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_106 :
    b6r3a_06b_odBoxOk 7
      ⟨2909, 2973, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_107 :
    b6r3a_06b_odBoxOk 7
      ⟨2973, 3037, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_108 :
    b6r3a_06b_odBoxOk 7
      ⟨3037, 3101, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_109 :
    b6r3a_06b_odBoxOk 7
      ⟨3101, 3165, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_110 :
    b6r3a_06b_odBoxOk 7
      ⟨3165, 3229, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_111 :
    b6r3a_06b_odBoxOk 7
      ⟨3229, 3293, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_112 :
    b6r3a_06b_odBoxOk 7
      ⟨3293, 3357, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_113 :
    b6r3a_06b_odBoxOk 7
      ⟨3357, 3421, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_114 :
    b6r3a_06b_odBoxOk 7
      ⟨3421, 3485, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_115 :
    b6r3a_06b_odBoxOk 7
      ⟨3485, 3549, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_116 :
    b6r3a_06b_odBoxOk 7
      ⟨3549, 3613, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_117 :
    b6r3a_06b_odBoxOk 7
      ⟨3613, 3741, 128, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_118 :
    b6r3a_06b_odBoxOk 7
      ⟨3741, 3869, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_119 :
    b6r3a_06b_odBoxOk 7
      ⟨3869, 3997, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_120 :
    b6r3a_06b_odBoxOk 7
      ⟨3997, 4125, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_121 :
    b6r3a_06b_odBoxOk 7
      ⟨4125, 4253, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_122 :
    b6r3a_06b_odBoxOk 7
      ⟨4253, 4381, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_123 :
    b6r3a_06b_odBoxOk 7
      ⟨4381, 4509, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_124 :
    b6r3a_06b_odBoxOk 7
      ⟨4509, 4637, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_125 :
    b6r3a_06b_odBoxOk 7
      ⟨4637, 4765, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_126 :
    b6r3a_06b_odBoxOk 7
      ⟨4765, 4893, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_127 :
    b6r3a_06b_odBoxOk 7
      ⟨4893, 5021, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_128 :
    b6r3a_06b_odBoxOk 7
      ⟨5021, 5149, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_129 :
    b6r3a_06b_odBoxOk 7
      ⟨5149, 5277, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_130 :
    b6r3a_06b_odBoxOk 7
      ⟨5277, 5405, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_131 :
    b6r3a_06b_odBoxOk 7
      ⟨5405, 5533, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_132 :
    b6r3a_06b_odBoxOk 7
      ⟨5533, 5661, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_133 :
    b6r3a_06b_odBoxOk 7
      ⟨5661, 5789, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_134 :
    b6r3a_06b_odBoxOk 7
      ⟨5789, 5917, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_135 :
    b6r3a_06b_odBoxOk 7
      ⟨5917, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_06b_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 7
      48 1
      1341 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 7
      48 1
      8 1 (b6r3a_06b_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_59 <|
  hr
private theorem b6r3a_06b_od7_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 7
      48 1
      3997 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 7
      48 1
      1341 128 (b6r3a_06b_od7_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_119 <|
  hr
private theorem b6r3a_06b_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 7
      48 1
      3997 128 b6r3a_06b_od7_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_06b_od7_135 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3a_06b_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_06b_pPos b6r3a_06b_pNeg b6r3a_06b_pPosCol b6r3a_06b_pNegCol
      20701 20708 55940 55950 40000 7
      48 1
      8 1 b6r3a_06b_od7_boxes = true :=
  b6r3a_06b_od7_ok_s0 <|
  b6r3a_06b_od7_ok_s1 <|
  b6r3a_06b_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
