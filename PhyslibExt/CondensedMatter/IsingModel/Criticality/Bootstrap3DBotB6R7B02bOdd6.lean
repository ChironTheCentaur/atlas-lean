/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B02bCore

/-!
# Mixed Odd Chunk 6 for `[0.518225,0.5184]x[1.39985,1.399915]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r7b_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r7b_02b_od6_0 :
    b6r7b_02b_odBoxOk 6
      ⟨56, 57, 8, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_1 :
    b6r7b_02b_odBoxOk 6
      ⟨57, 58, 8, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_2 :
    b6r7b_02b_odBoxOk 6
      ⟨58, 59, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_3 :
    b6r7b_02b_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_4 :
    b6r7b_02b_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_5 :
    b6r7b_02b_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_6 :
    b6r7b_02b_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_7 :
    b6r7b_02b_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_8 :
    b6r7b_02b_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_9 :
    b6r7b_02b_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_10 :
    b6r7b_02b_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_11 :
    b6r7b_02b_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_12 :
    b6r7b_02b_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_13 :
    b6r7b_02b_odBoxOk 6
      ⟨497, 498, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_14 :
    b6r7b_02b_odBoxOk 6
      ⟨498, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_15 :
    b6r7b_02b_odBoxOk 6
      ⟨499, 500, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_16 :
    b6r7b_02b_odBoxOk 6
      ⟨1000, 1001, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_17 :
    b6r7b_02b_odBoxOk 6
      ⟨1001, 1002, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_18 :
    b6r7b_02b_odBoxOk 6
      ⟨1002, 1003, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_19 :
    b6r7b_02b_odBoxOk 6
      ⟨1003, 1004, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_20 :
    b6r7b_02b_odBoxOk 6
      ⟨1004, 1005, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_21 :
    b6r7b_02b_odBoxOk 6
      ⟨1005, 1006, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_22 :
    b6r7b_02b_odBoxOk 6
      ⟨1006, 1007, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_23 :
    b6r7b_02b_odBoxOk 6
      ⟨1007, 1009, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_24 :
    b6r7b_02b_odBoxOk 6
      ⟨1009, 1011, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_25 :
    b6r7b_02b_odBoxOk 6
      ⟨1011, 1013, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_26 :
    b6r7b_02b_odBoxOk 6
      ⟨1013, 1017, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_27 :
    b6r7b_02b_odBoxOk 6
      ⟨1017, 1021, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_28 :
    b6r7b_02b_odBoxOk 6
      ⟨1021, 1025, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_29 :
    b6r7b_02b_odBoxOk 6
      ⟨1025, 1029, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_30 :
    b6r7b_02b_odBoxOk 6
      ⟨1029, 1037, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_31 :
    b6r7b_02b_odBoxOk 6
      ⟨1037, 1045, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_32 :
    b6r7b_02b_odBoxOk 6
      ⟨1045, 1053, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_33 :
    b6r7b_02b_odBoxOk 6
      ⟨1053, 1061, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_34 :
    b6r7b_02b_odBoxOk 6
      ⟨1061, 1069, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_35 :
    b6r7b_02b_odBoxOk 6
      ⟨1069, 1077, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_36 :
    b6r7b_02b_odBoxOk 6
      ⟨1077, 1085, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_37 :
    b6r7b_02b_odBoxOk 6
      ⟨1085, 1101, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_38 :
    b6r7b_02b_odBoxOk 6
      ⟨1101, 1117, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_39 :
    b6r7b_02b_odBoxOk 6
      ⟨1117, 1133, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_40 :
    b6r7b_02b_odBoxOk 6
      ⟨1133, 1149, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_41 :
    b6r7b_02b_odBoxOk 6
      ⟨1149, 1165, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_42 :
    b6r7b_02b_odBoxOk 6
      ⟨1165, 1181, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_43 :
    b6r7b_02b_odBoxOk 6
      ⟨1181, 1197, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_44 :
    b6r7b_02b_odBoxOk 6
      ⟨1197, 1213, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_45 :
    b6r7b_02b_odBoxOk 6
      ⟨1213, 1229, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_46 :
    b6r7b_02b_odBoxOk 6
      ⟨1229, 1245, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_47 :
    b6r7b_02b_odBoxOk 6
      ⟨1245, 1261, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_48 :
    b6r7b_02b_odBoxOk 6
      ⟨1261, 1277, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_49 :
    b6r7b_02b_odBoxOk 6
      ⟨1277, 1293, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_50 :
    b6r7b_02b_odBoxOk 6
      ⟨1293, 1309, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_51 :
    b6r7b_02b_odBoxOk 6
      ⟨1309, 1325, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_52 :
    b6r7b_02b_odBoxOk 6
      ⟨1325, 1341, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_53 :
    b6r7b_02b_odBoxOk 6
      ⟨1341, 1357, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_54 :
    b6r7b_02b_odBoxOk 6
      ⟨1357, 1373, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_55 :
    b6r7b_02b_odBoxOk 6
      ⟨1373, 1389, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_56 :
    b6r7b_02b_odBoxOk 6
      ⟨1389, 1405, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_57 :
    b6r7b_02b_odBoxOk 6
      ⟨1405, 1421, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_58 :
    b6r7b_02b_odBoxOk 6
      ⟨1421, 1437, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_59 :
    b6r7b_02b_odBoxOk 6
      ⟨1437, 1445, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_60 :
    b6r7b_02b_odBoxOk 6
      ⟨1445, 1453, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_61 :
    b6r7b_02b_odBoxOk 6
      ⟨1453, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_62 :
    b6r7b_02b_odBoxOk 6
      ⟨1461, 1469, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_63 :
    b6r7b_02b_odBoxOk 6
      ⟨1469, 1477, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_64 :
    b6r7b_02b_odBoxOk 6
      ⟨1477, 1485, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_65 :
    b6r7b_02b_odBoxOk 6
      ⟨1485, 1493, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_66 :
    b6r7b_02b_odBoxOk 6
      ⟨1493, 1501, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_67 :
    b6r7b_02b_odBoxOk 6
      ⟨1501, 1509, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_68 :
    b6r7b_02b_odBoxOk 6
      ⟨1509, 1517, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_69 :
    b6r7b_02b_odBoxOk 6
      ⟨1517, 1525, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_70 :
    b6r7b_02b_odBoxOk 6
      ⟨1525, 1533, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_71 :
    b6r7b_02b_odBoxOk 6
      ⟨1533, 1541, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_72 :
    b6r7b_02b_odBoxOk 6
      ⟨1541, 1549, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_73 :
    b6r7b_02b_odBoxOk 6
      ⟨1549, 1557, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_74 :
    b6r7b_02b_odBoxOk 6
      ⟨1557, 1565, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_75 :
    b6r7b_02b_odBoxOk 6
      ⟨1565, 1573, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_76 :
    b6r7b_02b_odBoxOk 6
      ⟨1573, 1581, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_77 :
    b6r7b_02b_odBoxOk 6
      ⟨1581, 1589, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_78 :
    b6r7b_02b_odBoxOk 6
      ⟨1589, 1605, 128, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_79 :
    b6r7b_02b_odBoxOk 6
      ⟨1605, 1621, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_80 :
    b6r7b_02b_odBoxOk 6
      ⟨1621, 1637, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_81 :
    b6r7b_02b_odBoxOk 6
      ⟨1637, 1653, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_82 :
    b6r7b_02b_odBoxOk 6
      ⟨1653, 1669, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_83 :
    b6r7b_02b_odBoxOk 6
      ⟨1669, 1685, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_84 :
    b6r7b_02b_odBoxOk 6
      ⟨1685, 1701, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_85 :
    b6r7b_02b_odBoxOk 6
      ⟨1701, 1717, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_86 :
    b6r7b_02b_odBoxOk 6
      ⟨1717, 1733, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_87 :
    b6r7b_02b_odBoxOk 6
      ⟨1733, 1765, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_88 :
    b6r7b_02b_odBoxOk 6
      ⟨1765, 1797, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_89 :
    b6r7b_02b_odBoxOk 6
      ⟨1797, 1829, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_90 :
    b6r7b_02b_odBoxOk 6
      ⟨1829, 1861, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_91 :
    b6r7b_02b_odBoxOk 6
      ⟨1861, 1893, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_92 :
    b6r7b_02b_odBoxOk 6
      ⟨1893, 1925, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_93 :
    b6r7b_02b_odBoxOk 6
      ⟨1925, 1957, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_94 :
    b6r7b_02b_odBoxOk 6
      ⟨1957, 1989, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_95 :
    b6r7b_02b_odBoxOk 6
      ⟨1989, 2021, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_96 :
    b6r7b_02b_odBoxOk 6
      ⟨2021, 2053, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_97 :
    b6r7b_02b_odBoxOk 6
      ⟨2053, 2117, 128, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_98 :
    b6r7b_02b_odBoxOk 6
      ⟨2117, 2181, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_99 :
    b6r7b_02b_odBoxOk 6
      ⟨2181, 2245, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_100 :
    b6r7b_02b_odBoxOk 6
      ⟨2245, 2309, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_101 :
    b6r7b_02b_odBoxOk 6
      ⟨2309, 2373, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_102 :
    b6r7b_02b_odBoxOk 6
      ⟨2373, 2437, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_103 :
    b6r7b_02b_odBoxOk 6
      ⟨2437, 2501, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_104 :
    b6r7b_02b_odBoxOk 6
      ⟨2501, 2565, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_105 :
    b6r7b_02b_odBoxOk 6
      ⟨2565, 2629, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_106 :
    b6r7b_02b_odBoxOk 6
      ⟨2629, 2693, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_107 :
    b6r7b_02b_odBoxOk 6
      ⟨2693, 2757, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_108 :
    b6r7b_02b_odBoxOk 6
      ⟨2757, 2885, 128, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_109 :
    b6r7b_02b_odBoxOk 6
      ⟨2885, 3013, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_110 :
    b6r7b_02b_odBoxOk 6
      ⟨3013, 3141, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_111 :
    b6r7b_02b_odBoxOk 6
      ⟨3141, 3269, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_112 :
    b6r7b_02b_odBoxOk 6
      ⟨3269, 3397, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_113 :
    b6r7b_02b_odBoxOk 6
      ⟨3397, 3525, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_114 :
    b6r7b_02b_odBoxOk 6
      ⟨3525, 3653, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_115 :
    b6r7b_02b_odBoxOk 6
      ⟨3653, 3781, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_116 :
    b6r7b_02b_odBoxOk 6
      ⟨3781, 3909, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_117 :
    b6r7b_02b_odBoxOk 6
      ⟨3909, 4037, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_118 :
    b6r7b_02b_odBoxOk 6
      ⟨4037, 4165, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_119 :
    b6r7b_02b_odBoxOk 6
      ⟨4165, 4293, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_120 :
    b6r7b_02b_odBoxOk 6
      ⟨4293, 4421, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_121 :
    b6r7b_02b_odBoxOk 6
      ⟨4421, 4677, 128, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_122 :
    b6r7b_02b_odBoxOk 6
      ⟨4677, 4933, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_123 :
    b6r7b_02b_odBoxOk 6
      ⟨4933, 5189, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_124 :
    b6r7b_02b_odBoxOk 6
      ⟨5189, 5445, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_125 :
    b6r7b_02b_odBoxOk 6
      ⟨5445, 5701, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_126 :
    b6r7b_02b_odBoxOk 6
      ⟨11402, 11845, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_127 :
    b6r7b_02b_odBoxOk 6
      ⟨11845, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_02b_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 6
      48 1
      1445 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 6
      48 1
      7 1 (b6r7b_02b_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_59 <|
  hr
private theorem b6r7b_02b_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 6
      48 1
      4293 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 6
      48 1
      1445 128 (b6r7b_02b_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_119 <|
  hr
private theorem b6r7b_02b_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 6
      48 1
      4293 128 b6r7b_02b_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_02b_od6_127 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r7b_02b_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_02b_pPos b6r7b_02b_pNeg b6r7b_02b_pPosCol b6r7b_02b_pNegCol
      103645 103680 279970 279983 200000 6
      48 1
      7 1 b6r7b_02b_od6_boxes = true :=
  b6r7b_02b_od6_ok_s0 <|
  b6r7b_02b_od6_ok_s1 <|
  b6r7b_02b_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
