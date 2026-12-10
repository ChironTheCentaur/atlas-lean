/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA07aCore

/-!
# Mixed Odd Chunk 6 for `[0.516,0.5165]x[1.364688,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9aaa_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_07a_od6_0 :
    m9aaa_07a_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_1 :
    m9aaa_07a_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_2 :
    m9aaa_07a_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_3 :
    m9aaa_07a_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_4 :
    m9aaa_07a_odBoxOk 6
      ⟨116, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_5 :
    m9aaa_07a_odBoxOk 6
      ⟨234, 235, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_6 :
    m9aaa_07a_odBoxOk 6
      ⟨235, 236, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_7 :
    m9aaa_07a_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_8 :
    m9aaa_07a_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_9 :
    m9aaa_07a_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_10 :
    m9aaa_07a_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_11 :
    m9aaa_07a_odBoxOk 6
      ⟨480, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_12 :
    m9aaa_07a_odBoxOk 6
      ⟨481, 482, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_13 :
    m9aaa_07a_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_14 :
    m9aaa_07a_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_15 :
    m9aaa_07a_odBoxOk 6
      ⟨484, 485, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_16 :
    m9aaa_07a_odBoxOk 6
      ⟨485, 486, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_17 :
    m9aaa_07a_odBoxOk 6
      ⟨486, 487, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_18 :
    m9aaa_07a_odBoxOk 6
      ⟨974, 975, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_19 :
    m9aaa_07a_odBoxOk 6
      ⟨975, 976, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_20 :
    m9aaa_07a_odBoxOk 6
      ⟨976, 977, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_21 :
    m9aaa_07a_odBoxOk 6
      ⟨977, 978, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_22 :
    m9aaa_07a_odBoxOk 6
      ⟨978, 979, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_23 :
    m9aaa_07a_odBoxOk 6
      ⟨979, 981, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_24 :
    m9aaa_07a_odBoxOk 6
      ⟨981, 983, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_25 :
    m9aaa_07a_odBoxOk 6
      ⟨983, 985, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_26 :
    m9aaa_07a_odBoxOk 6
      ⟨985, 987, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_27 :
    m9aaa_07a_odBoxOk 6
      ⟨987, 989, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_28 :
    m9aaa_07a_odBoxOk 6
      ⟨989, 991, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_29 :
    m9aaa_07a_odBoxOk 6
      ⟨991, 993, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_30 :
    m9aaa_07a_odBoxOk 6
      ⟨993, 997, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_31 :
    m9aaa_07a_odBoxOk 6
      ⟨997, 1001, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_32 :
    m9aaa_07a_odBoxOk 6
      ⟨1001, 1005, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_33 :
    m9aaa_07a_odBoxOk 6
      ⟨1005, 1009, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_34 :
    m9aaa_07a_odBoxOk 6
      ⟨1009, 1013, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_35 :
    m9aaa_07a_odBoxOk 6
      ⟨1013, 1017, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_36 :
    m9aaa_07a_odBoxOk 6
      ⟨1017, 1021, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_37 :
    m9aaa_07a_odBoxOk 6
      ⟨1021, 1025, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_38 :
    m9aaa_07a_odBoxOk 6
      ⟨1025, 1029, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_39 :
    m9aaa_07a_odBoxOk 6
      ⟨1029, 1037, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_40 :
    m9aaa_07a_odBoxOk 6
      ⟨1037, 1045, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_41 :
    m9aaa_07a_odBoxOk 6
      ⟨1045, 1053, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_42 :
    m9aaa_07a_odBoxOk 6
      ⟨1053, 1061, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_43 :
    m9aaa_07a_odBoxOk 6
      ⟨1061, 1069, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_44 :
    m9aaa_07a_odBoxOk 6
      ⟨1069, 1077, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_45 :
    m9aaa_07a_odBoxOk 6
      ⟨1077, 1085, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_46 :
    m9aaa_07a_odBoxOk 6
      ⟨1085, 1093, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_47 :
    m9aaa_07a_odBoxOk 6
      ⟨1093, 1101, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_48 :
    m9aaa_07a_odBoxOk 6
      ⟨1101, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_49 :
    m9aaa_07a_odBoxOk 6
      ⟨1109, 1117, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_50 :
    m9aaa_07a_odBoxOk 6
      ⟨1117, 1125, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_51 :
    m9aaa_07a_odBoxOk 6
      ⟨1125, 1133, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_52 :
    m9aaa_07a_odBoxOk 6
      ⟨1133, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_53 :
    m9aaa_07a_odBoxOk 6
      ⟨1141, 1149, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_54 :
    m9aaa_07a_odBoxOk 6
      ⟨1149, 1157, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_55 :
    m9aaa_07a_odBoxOk 6
      ⟨1157, 1165, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_56 :
    m9aaa_07a_odBoxOk 6
      ⟨1165, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_57 :
    m9aaa_07a_odBoxOk 6
      ⟨1173, 1181, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_58 :
    m9aaa_07a_odBoxOk 6
      ⟨1181, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_59 :
    m9aaa_07a_odBoxOk 6
      ⟨1189, 1197, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_60 :
    m9aaa_07a_odBoxOk 6
      ⟨1197, 1205, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_61 :
    m9aaa_07a_odBoxOk 6
      ⟨1205, 1213, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_62 :
    m9aaa_07a_odBoxOk 6
      ⟨1213, 1221, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_63 :
    m9aaa_07a_odBoxOk 6
      ⟨1221, 1229, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_64 :
    m9aaa_07a_odBoxOk 6
      ⟨1229, 1237, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_65 :
    m9aaa_07a_odBoxOk 6
      ⟨1237, 1245, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_66 :
    m9aaa_07a_odBoxOk 6
      ⟨1245, 1253, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_67 :
    m9aaa_07a_odBoxOk 6
      ⟨1253, 1261, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_68 :
    m9aaa_07a_odBoxOk 6
      ⟨1261, 1269, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_69 :
    m9aaa_07a_odBoxOk 6
      ⟨1269, 1277, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_70 :
    m9aaa_07a_odBoxOk 6
      ⟨1277, 1285, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_71 :
    m9aaa_07a_odBoxOk 6
      ⟨1285, 1293, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_72 :
    m9aaa_07a_odBoxOk 6
      ⟨1293, 1301, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_73 :
    m9aaa_07a_odBoxOk 6
      ⟨1301, 1309, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_74 :
    m9aaa_07a_odBoxOk 6
      ⟨1309, 1317, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_75 :
    m9aaa_07a_odBoxOk 6
      ⟨1317, 1325, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_76 :
    m9aaa_07a_odBoxOk 6
      ⟨1325, 1333, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_77 :
    m9aaa_07a_odBoxOk 6
      ⟨1333, 1341, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_78 :
    m9aaa_07a_odBoxOk 6
      ⟨1341, 1349, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_79 :
    m9aaa_07a_odBoxOk 6
      ⟨1349, 1357, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_80 :
    m9aaa_07a_odBoxOk 6
      ⟨1357, 1365, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_81 :
    m9aaa_07a_odBoxOk 6
      ⟨1365, 1373, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_82 :
    m9aaa_07a_odBoxOk 6
      ⟨1373, 1381, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_83 :
    m9aaa_07a_odBoxOk 6
      ⟨1381, 1389, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_84 :
    m9aaa_07a_odBoxOk 6
      ⟨1389, 1397, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_85 :
    m9aaa_07a_odBoxOk 6
      ⟨1397, 1405, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_86 :
    m9aaa_07a_odBoxOk 6
      ⟨1405, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_87 :
    m9aaa_07a_odBoxOk 6
      ⟨1413, 1421, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_88 :
    m9aaa_07a_odBoxOk 6
      ⟨1421, 1429, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_89 :
    m9aaa_07a_odBoxOk 6
      ⟨1429, 1437, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_90 :
    m9aaa_07a_odBoxOk 6
      ⟨1437, 1445, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_91 :
    m9aaa_07a_odBoxOk 6
      ⟨1445, 1453, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_92 :
    m9aaa_07a_odBoxOk 6
      ⟨1453, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_93 :
    m9aaa_07a_odBoxOk 6
      ⟨1461, 1469, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_94 :
    m9aaa_07a_odBoxOk 6
      ⟨1469, 1477, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_95 :
    m9aaa_07a_odBoxOk 6
      ⟨1477, 1485, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_96 :
    m9aaa_07a_odBoxOk 6
      ⟨1485, 1493, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_97 :
    m9aaa_07a_odBoxOk 6
      ⟨1493, 1501, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_98 :
    m9aaa_07a_odBoxOk 6
      ⟨1501, 1509, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_99 :
    m9aaa_07a_odBoxOk 6
      ⟨1509, 1517, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_100 :
    m9aaa_07a_odBoxOk 6
      ⟨1517, 1525, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_101 :
    m9aaa_07a_odBoxOk 6
      ⟨1525, 1533, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_102 :
    m9aaa_07a_odBoxOk 6
      ⟨1533, 1541, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_103 :
    m9aaa_07a_odBoxOk 6
      ⟨1541, 1549, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_104 :
    m9aaa_07a_odBoxOk 6
      ⟨1549, 1557, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_105 :
    m9aaa_07a_odBoxOk 6
      ⟨1557, 1565, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_106 :
    m9aaa_07a_odBoxOk 6
      ⟨1565, 1573, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_107 :
    m9aaa_07a_odBoxOk 6
      ⟨1573, 1581, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_108 :
    m9aaa_07a_odBoxOk 6
      ⟨1581, 1589, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_109 :
    m9aaa_07a_odBoxOk 6
      ⟨1589, 1597, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_110 :
    m9aaa_07a_odBoxOk 6
      ⟨1597, 1605, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_111 :
    m9aaa_07a_odBoxOk 6
      ⟨1605, 1613, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_112 :
    m9aaa_07a_odBoxOk 6
      ⟨1613, 1629, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_113 :
    m9aaa_07a_odBoxOk 6
      ⟨1629, 1645, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_114 :
    m9aaa_07a_odBoxOk 6
      ⟨1645, 1661, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_115 :
    m9aaa_07a_odBoxOk 6
      ⟨1661, 1677, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_116 :
    m9aaa_07a_odBoxOk 6
      ⟨1677, 1693, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_117 :
    m9aaa_07a_odBoxOk 6
      ⟨1693, 1709, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_118 :
    m9aaa_07a_odBoxOk 6
      ⟨1709, 1725, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_119 :
    m9aaa_07a_odBoxOk 6
      ⟨1725, 1741, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_120 :
    m9aaa_07a_odBoxOk 6
      ⟨1741, 1757, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_121 :
    m9aaa_07a_odBoxOk 6
      ⟨1757, 1773, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_122 :
    m9aaa_07a_odBoxOk 6
      ⟨1773, 1789, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_123 :
    m9aaa_07a_odBoxOk 6
      ⟨1789, 1805, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_124 :
    m9aaa_07a_odBoxOk 6
      ⟨1805, 1821, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_125 :
    m9aaa_07a_odBoxOk 6
      ⟨1821, 1837, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_126 :
    m9aaa_07a_odBoxOk 6
      ⟨1837, 1853, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_127 :
    m9aaa_07a_odBoxOk 6
      ⟨1853, 1869, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_128 :
    m9aaa_07a_odBoxOk 6
      ⟨1869, 1901, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_129 :
    m9aaa_07a_odBoxOk 6
      ⟨1901, 1933, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_130 :
    m9aaa_07a_odBoxOk 6
      ⟨1933, 1965, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_131 :
    m9aaa_07a_odBoxOk 6
      ⟨1965, 1997, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_132 :
    m9aaa_07a_odBoxOk 6
      ⟨1997, 2029, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_133 :
    m9aaa_07a_odBoxOk 6
      ⟨2029, 2061, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_134 :
    m9aaa_07a_odBoxOk 6
      ⟨2061, 2093, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_135 :
    m9aaa_07a_odBoxOk 6
      ⟨2093, 2125, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_136 :
    m9aaa_07a_odBoxOk 6
      ⟨2125, 2157, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_137 :
    m9aaa_07a_odBoxOk 6
      ⟨2157, 2189, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_138 :
    m9aaa_07a_odBoxOk 6
      ⟨2189, 2221, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_139 :
    m9aaa_07a_odBoxOk 6
      ⟨2221, 2253, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_140 :
    m9aaa_07a_odBoxOk 6
      ⟨2253, 2285, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_141 :
    m9aaa_07a_odBoxOk 6
      ⟨2285, 2317, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_142 :
    m9aaa_07a_odBoxOk 6
      ⟨2317, 2349, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_143 :
    m9aaa_07a_odBoxOk 6
      ⟨2349, 2413, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_144 :
    m9aaa_07a_odBoxOk 6
      ⟨2413, 2477, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_145 :
    m9aaa_07a_odBoxOk 6
      ⟨2477, 2541, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_146 :
    m9aaa_07a_odBoxOk 6
      ⟨2541, 2605, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_147 :
    m9aaa_07a_odBoxOk 6
      ⟨2605, 2669, 128, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_148 :
    m9aaa_07a_odBoxOk 6
      ⟨2669, 2733, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_149 :
    m9aaa_07a_odBoxOk 6
      ⟨2733, 2797, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_150 :
    m9aaa_07a_odBoxOk 6
      ⟨2797, 2861, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_151 :
    m9aaa_07a_odBoxOk 6
      ⟨2861, 2925, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_152 :
    m9aaa_07a_odBoxOk 6
      ⟨2925, 2989, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_153 :
    m9aaa_07a_odBoxOk 6
      ⟨2989, 3053, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_154 :
    m9aaa_07a_odBoxOk 6
      ⟨3053, 3117, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_155 :
    m9aaa_07a_odBoxOk 6
      ⟨3117, 3181, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_156 :
    m9aaa_07a_odBoxOk 6
      ⟨3181, 3245, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_157 :
    m9aaa_07a_odBoxOk 6
      ⟨3245, 3309, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_158 :
    m9aaa_07a_odBoxOk 6
      ⟨3309, 3437, 128, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_159 :
    m9aaa_07a_odBoxOk 6
      ⟨3437, 3565, 128, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_160 :
    m9aaa_07a_odBoxOk 6
      ⟨3565, 3693, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_161 :
    m9aaa_07a_odBoxOk 6
      ⟨3693, 3821, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_162 :
    m9aaa_07a_odBoxOk 6
      ⟨3821, 3949, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_163 :
    m9aaa_07a_odBoxOk 6
      ⟨3949, 4077, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_164 :
    m9aaa_07a_odBoxOk 6
      ⟨4077, 4205, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_165 :
    m9aaa_07a_odBoxOk 6
      ⟨4205, 4333, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_166 :
    m9aaa_07a_odBoxOk 6
      ⟨4333, 4461, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_167 :
    m9aaa_07a_odBoxOk 6
      ⟨4461, 4589, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_168 :
    m9aaa_07a_odBoxOk 6
      ⟨4589, 4717, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_169 :
    m9aaa_07a_odBoxOk 6
      ⟨4717, 4845, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_170 :
    m9aaa_07a_odBoxOk 6
      ⟨4845, 4973, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_171 :
    m9aaa_07a_odBoxOk 6
      ⟨4973, 5101, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_172 :
    m9aaa_07a_odBoxOk 6
      ⟨5101, 5229, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_173 :
    m9aaa_07a_odBoxOk 6
      ⟨5229, 5357, 128, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_174 :
    m9aaa_07a_odBoxOk 6
      ⟨5357, 5613, 128, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_175 :
    m9aaa_07a_odBoxOk 6
      ⟨5613, 5869, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_176 :
    m9aaa_07a_odBoxOk 6
      ⟨5869, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07a_pPos m9aaa_07a_pNeg m9aaa_07a_pPosCol m9aaa_07a_pNegCol
      8256 8264 21835 21860 16000 6
      48 1
      1197 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07a_pPos m9aaa_07a_pNeg m9aaa_07a_pPosCol m9aaa_07a_pNegCol
      8256 8264 21835 21860 16000 6
      48 1
      7 1 (m9aaa_07a_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_59 <|
  hr
private theorem m9aaa_07a_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07a_pPos m9aaa_07a_pNeg m9aaa_07a_pPosCol m9aaa_07a_pNegCol
      8256 8264 21835 21860 16000 6
      48 1
      1741 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07a_pPos m9aaa_07a_pNeg m9aaa_07a_pPosCol m9aaa_07a_pNegCol
      8256 8264 21835 21860 16000 6
      48 1
      1197 128 (m9aaa_07a_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_119 <|
  hr
private theorem m9aaa_07a_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07a_pPos m9aaa_07a_pNeg m9aaa_07a_pPosCol m9aaa_07a_pNegCol
      8256 8264 21835 21860 16000 6
      48 1
      1741 128 m9aaa_07a_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od6_176 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_07a_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07a_pPos m9aaa_07a_pNeg m9aaa_07a_pPosCol m9aaa_07a_pNegCol
      8256 8264 21835 21860 16000 6
      48 1
      7 1 m9aaa_07a_od6_boxes = true :=
  m9aaa_07a_od6_ok_s0 <|
  m9aaa_07a_od6_ok_s1 <|
  m9aaa_07a_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
