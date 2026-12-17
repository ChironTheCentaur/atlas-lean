/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07aCore

/-!
# Mixed Odd Chunk 3 for `[0.51735,0.517525]x[1.39775,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6sh_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07a_od3_0 :
    b6sh_07a_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_1 :
    b6sh_07a_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_2 :
    b6sh_07a_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_3 :
    b6sh_07a_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_4 :
    b6sh_07a_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_5 :
    b6sh_07a_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_6 :
    b6sh_07a_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_7 :
    b6sh_07a_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_8 :
    b6sh_07a_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_9 :
    b6sh_07a_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_10 :
    b6sh_07a_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_11 :
    b6sh_07a_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_12 :
    b6sh_07a_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_13 :
    b6sh_07a_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_14 :
    b6sh_07a_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_15 :
    b6sh_07a_odBoxOk 3
      ⟨143, 144, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_16 :
    b6sh_07a_odBoxOk 3
      ⟨288, 289, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_17 :
    b6sh_07a_odBoxOk 3
      ⟨578, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_18 :
    b6sh_07a_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_19 :
    b6sh_07a_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_20 :
    b6sh_07a_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_21 :
    b6sh_07a_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_22 :
    b6sh_07a_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_23 :
    b6sh_07a_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_24 :
    b6sh_07a_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_25 :
    b6sh_07a_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_26 :
    b6sh_07a_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_27 :
    b6sh_07a_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_28 :
    b6sh_07a_odBoxOk 3
      ⟨589, 590, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_29 :
    b6sh_07a_odBoxOk 3
      ⟨590, 591, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_30 :
    b6sh_07a_odBoxOk 3
      ⟨591, 592, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_31 :
    b6sh_07a_odBoxOk 3
      ⟨1184, 1185, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_32 :
    b6sh_07a_odBoxOk 3
      ⟨1185, 1186, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_33 :
    b6sh_07a_odBoxOk 3
      ⟨1186, 1187, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_34 :
    b6sh_07a_odBoxOk 3
      ⟨1187, 1188, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_35 :
    b6sh_07a_odBoxOk 3
      ⟨1188, 1189, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_36 :
    b6sh_07a_odBoxOk 3
      ⟨1189, 1190, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_37 :
    b6sh_07a_odBoxOk 3
      ⟨1190, 1191, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_38 :
    b6sh_07a_odBoxOk 3
      ⟨1191, 1192, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_39 :
    b6sh_07a_odBoxOk 3
      ⟨1192, 1193, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_40 :
    b6sh_07a_odBoxOk 3
      ⟨1193, 1195, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_41 :
    b6sh_07a_odBoxOk 3
      ⟨1195, 1197, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_42 :
    b6sh_07a_odBoxOk 3
      ⟨1197, 1199, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_43 :
    b6sh_07a_odBoxOk 3
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_44 :
    b6sh_07a_odBoxOk 3
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_45 :
    b6sh_07a_odBoxOk 3
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_46 :
    b6sh_07a_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_47 :
    b6sh_07a_odBoxOk 3
      ⟨1207, 1209, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_48 :
    b6sh_07a_odBoxOk 3
      ⟨1209, 1213, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_49 :
    b6sh_07a_odBoxOk 3
      ⟨1213, 1217, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_50 :
    b6sh_07a_odBoxOk 3
      ⟨1217, 1221, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_51 :
    b6sh_07a_odBoxOk 3
      ⟨1221, 1225, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_52 :
    b6sh_07a_odBoxOk 3
      ⟨1225, 1229, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_53 :
    b6sh_07a_odBoxOk 3
      ⟨1229, 1233, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_54 :
    b6sh_07a_odBoxOk 3
      ⟨1233, 1237, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_55 :
    b6sh_07a_odBoxOk 3
      ⟨1237, 1241, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_56 :
    b6sh_07a_odBoxOk 3
      ⟨1241, 1245, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_57 :
    b6sh_07a_odBoxOk 3
      ⟨1245, 1253, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_58 :
    b6sh_07a_odBoxOk 3
      ⟨1253, 1261, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_59 :
    b6sh_07a_odBoxOk 3
      ⟨1261, 1269, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_60 :
    b6sh_07a_odBoxOk 3
      ⟨1269, 1277, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_61 :
    b6sh_07a_odBoxOk 3
      ⟨1277, 1285, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_62 :
    b6sh_07a_odBoxOk 3
      ⟨1285, 1293, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_63 :
    b6sh_07a_odBoxOk 3
      ⟨1293, 1301, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_64 :
    b6sh_07a_odBoxOk 3
      ⟨1301, 1309, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_65 :
    b6sh_07a_odBoxOk 3
      ⟨1309, 1317, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_66 :
    b6sh_07a_odBoxOk 3
      ⟨1317, 1325, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_67 :
    b6sh_07a_odBoxOk 3
      ⟨1325, 1333, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_68 :
    b6sh_07a_odBoxOk 3
      ⟨1333, 1349, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_69 :
    b6sh_07a_odBoxOk 3
      ⟨1349, 1365, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_70 :
    b6sh_07a_odBoxOk 3
      ⟨1365, 1381, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_71 :
    b6sh_07a_odBoxOk 3
      ⟨1381, 1397, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_72 :
    b6sh_07a_odBoxOk 3
      ⟨1397, 1413, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_73 :
    b6sh_07a_odBoxOk 3
      ⟨1413, 1429, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_74 :
    b6sh_07a_odBoxOk 3
      ⟨1429, 1445, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_75 :
    b6sh_07a_odBoxOk 3
      ⟨1445, 1461, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_76 :
    b6sh_07a_odBoxOk 3
      ⟨1461, 1477, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_77 :
    b6sh_07a_odBoxOk 3
      ⟨1477, 1493, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_78 :
    b6sh_07a_odBoxOk 3
      ⟨1493, 1509, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_79 :
    b6sh_07a_odBoxOk 3
      ⟨1509, 1525, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_80 :
    b6sh_07a_odBoxOk 3
      ⟨1525, 1541, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_81 :
    b6sh_07a_odBoxOk 3
      ⟨1541, 1557, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_82 :
    b6sh_07a_odBoxOk 3
      ⟨1557, 1573, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_83 :
    b6sh_07a_odBoxOk 3
      ⟨1573, 1589, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_84 :
    b6sh_07a_odBoxOk 3
      ⟨1589, 1605, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_85 :
    b6sh_07a_odBoxOk 3
      ⟨1605, 1621, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_86 :
    b6sh_07a_odBoxOk 3
      ⟨1621, 1637, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_87 :
    b6sh_07a_odBoxOk 3
      ⟨1637, 1653, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_88 :
    b6sh_07a_odBoxOk 3
      ⟨1653, 1669, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_89 :
    b6sh_07a_odBoxOk 3
      ⟨1669, 1685, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_90 :
    b6sh_07a_odBoxOk 3
      ⟨1685, 1701, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_91 :
    b6sh_07a_odBoxOk 3
      ⟨1701, 1717, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_92 :
    b6sh_07a_odBoxOk 3
      ⟨1717, 1733, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_93 :
    b6sh_07a_odBoxOk 3
      ⟨1733, 1749, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_94 :
    b6sh_07a_odBoxOk 3
      ⟨1749, 1765, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_95 :
    b6sh_07a_odBoxOk 3
      ⟨1765, 1781, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_96 :
    b6sh_07a_odBoxOk 3
      ⟨1781, 1797, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_97 :
    b6sh_07a_odBoxOk 3
      ⟨1797, 1813, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_98 :
    b6sh_07a_odBoxOk 3
      ⟨1813, 1829, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_99 :
    b6sh_07a_odBoxOk 3
      ⟨1829, 1845, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_100 :
    b6sh_07a_odBoxOk 3
      ⟨1845, 1861, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_101 :
    b6sh_07a_odBoxOk 3
      ⟨1861, 1877, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_102 :
    b6sh_07a_odBoxOk 3
      ⟨1877, 1893, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_103 :
    b6sh_07a_odBoxOk 3
      ⟨1893, 1909, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_104 :
    b6sh_07a_odBoxOk 3
      ⟨1909, 1917, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_105 :
    b6sh_07a_odBoxOk 3
      ⟨1917, 1925, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_106 :
    b6sh_07a_odBoxOk 3
      ⟨1925, 1933, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_107 :
    b6sh_07a_odBoxOk 3
      ⟨1933, 1941, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_108 :
    b6sh_07a_odBoxOk 3
      ⟨1941, 1949, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_109 :
    b6sh_07a_odBoxOk 3
      ⟨1949, 1957, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_110 :
    b6sh_07a_odBoxOk 3
      ⟨1957, 1965, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_111 :
    b6sh_07a_odBoxOk 3
      ⟨1965, 1973, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_112 :
    b6sh_07a_odBoxOk 3
      ⟨1973, 1981, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_113 :
    b6sh_07a_odBoxOk 3
      ⟨1981, 1989, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_114 :
    b6sh_07a_odBoxOk 3
      ⟨1989, 1997, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_115 :
    b6sh_07a_odBoxOk 3
      ⟨1997, 2005, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_116 :
    b6sh_07a_odBoxOk 3
      ⟨2005, 2013, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_117 :
    b6sh_07a_odBoxOk 3
      ⟨2013, 2017, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_118 :
    b6sh_07a_odBoxOk 3
      ⟨2017, 2021, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_119 :
    b6sh_07a_odBoxOk 3
      ⟨2021, 2025, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_120 :
    b6sh_07a_odBoxOk 3
      ⟨2025, 2029, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_121 :
    b6sh_07a_odBoxOk 3
      ⟨2029, 2033, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_122 :
    b6sh_07a_odBoxOk 3
      ⟨2033, 2037, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_123 :
    b6sh_07a_odBoxOk 3
      ⟨2037, 2041, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_124 :
    b6sh_07a_odBoxOk 3
      ⟨2041, 2045, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_125 :
    b6sh_07a_odBoxOk 3
      ⟨2045, 2049, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_126 :
    b6sh_07a_odBoxOk 3
      ⟨2049, 2053, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_127 :
    b6sh_07a_odBoxOk 3
      ⟨2053, 2057, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_128 :
    b6sh_07a_odBoxOk 3
      ⟨2057, 2061, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_129 :
    b6sh_07a_odBoxOk 3
      ⟨2061, 2065, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_130 :
    b6sh_07a_odBoxOk 3
      ⟨2065, 2069, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_131 :
    b6sh_07a_odBoxOk 3
      ⟨2069, 2073, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_132 :
    b6sh_07a_odBoxOk 3
      ⟨2073, 2077, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_133 :
    b6sh_07a_odBoxOk 3
      ⟨2077, 2081, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_134 :
    b6sh_07a_odBoxOk 3
      ⟨2081, 2085, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_135 :
    b6sh_07a_odBoxOk 3
      ⟨2085, 2089, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_136 :
    b6sh_07a_odBoxOk 3
      ⟨2089, 2093, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_137 :
    b6sh_07a_odBoxOk 3
      ⟨2093, 2097, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_138 :
    b6sh_07a_odBoxOk 3
      ⟨2097, 2101, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_139 :
    b6sh_07a_odBoxOk 3
      ⟨2101, 2109, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_140 :
    b6sh_07a_odBoxOk 3
      ⟨2109, 2117, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_141 :
    b6sh_07a_odBoxOk 3
      ⟨2117, 2125, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_142 :
    b6sh_07a_odBoxOk 3
      ⟨2125, 2133, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_143 :
    b6sh_07a_odBoxOk 3
      ⟨2133, 2141, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_144 :
    b6sh_07a_odBoxOk 3
      ⟨2141, 2149, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_145 :
    b6sh_07a_odBoxOk 3
      ⟨2149, 2157, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_146 :
    b6sh_07a_odBoxOk 3
      ⟨2157, 2165, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_147 :
    b6sh_07a_odBoxOk 3
      ⟨2165, 2173, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_148 :
    b6sh_07a_odBoxOk 3
      ⟨2173, 2181, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_149 :
    b6sh_07a_odBoxOk 3
      ⟨2181, 2197, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_150 :
    b6sh_07a_odBoxOk 3
      ⟨2197, 2213, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_151 :
    b6sh_07a_odBoxOk 3
      ⟨2213, 2229, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_152 :
    b6sh_07a_odBoxOk 3
      ⟨2229, 2245, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_153 :
    b6sh_07a_odBoxOk 3
      ⟨2245, 2261, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_154 :
    b6sh_07a_odBoxOk 3
      ⟨2261, 2277, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_155 :
    b6sh_07a_odBoxOk 3
      ⟨2277, 2293, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_156 :
    b6sh_07a_odBoxOk 3
      ⟨2293, 2309, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_157 :
    b6sh_07a_odBoxOk 3
      ⟨2309, 2325, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_158 :
    b6sh_07a_odBoxOk 3
      ⟨2325, 2341, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_159 :
    b6sh_07a_odBoxOk 3
      ⟨2341, 2357, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_160 :
    b6sh_07a_odBoxOk 3
      ⟨2357, 2389, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_161 :
    b6sh_07a_odBoxOk 3
      ⟨2389, 2421, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_162 :
    b6sh_07a_odBoxOk 3
      ⟨2421, 2453, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_163 :
    b6sh_07a_odBoxOk 3
      ⟨2453, 2485, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_164 :
    b6sh_07a_odBoxOk 3
      ⟨2485, 2517, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_165 :
    b6sh_07a_odBoxOk 3
      ⟨2517, 2549, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_166 :
    b6sh_07a_odBoxOk 3
      ⟨2549, 2581, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_167 :
    b6sh_07a_odBoxOk 3
      ⟨2581, 2613, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_168 :
    b6sh_07a_odBoxOk 3
      ⟨2613, 2645, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_169 :
    b6sh_07a_odBoxOk 3
      ⟨2645, 2677, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_170 :
    b6sh_07a_odBoxOk 3
      ⟨2677, 2709, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_171 :
    b6sh_07a_odBoxOk 3
      ⟨2709, 2741, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_172 :
    b6sh_07a_odBoxOk 3
      ⟨2741, 2805, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_173 :
    b6sh_07a_odBoxOk 3
      ⟨2805, 2869, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_174 :
    b6sh_07a_odBoxOk 3
      ⟨2869, 2933, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_175 :
    b6sh_07a_odBoxOk 3
      ⟨2933, 2997, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_176 :
    b6sh_07a_odBoxOk 3
      ⟨2997, 3061, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_177 :
    b6sh_07a_odBoxOk 3
      ⟨3061, 3125, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_178 :
    b6sh_07a_odBoxOk 3
      ⟨3125, 3189, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_179 :
    b6sh_07a_odBoxOk 3
      ⟨3189, 3253, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_180 :
    b6sh_07a_odBoxOk 3
      ⟨3253, 3317, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_181 :
    b6sh_07a_odBoxOk 3
      ⟨3317, 3381, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_182 :
    b6sh_07a_odBoxOk 3
      ⟨3381, 3445, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_183 :
    b6sh_07a_odBoxOk 3
      ⟨3445, 3509, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_184 :
    b6sh_07a_odBoxOk 3
      ⟨3509, 3573, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_185 :
    b6sh_07a_odBoxOk 3
      ⟨3573, 3701, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_186 :
    b6sh_07a_odBoxOk 3
      ⟨3701, 3829, 256, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_187 :
    b6sh_07a_odBoxOk 3
      ⟨3829, 3957, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_188 :
    b6sh_07a_odBoxOk 3
      ⟨3957, 4085, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_189 :
    b6sh_07a_odBoxOk 3
      ⟨4085, 4213, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_190 :
    b6sh_07a_odBoxOk 3
      ⟨4213, 4341, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_191 :
    b6sh_07a_odBoxOk 3
      ⟨4341, 4469, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_192 :
    b6sh_07a_odBoxOk 3
      ⟨4469, 4597, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_193 :
    b6sh_07a_odBoxOk 3
      ⟨4597, 4725, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_194 :
    b6sh_07a_odBoxOk 3
      ⟨4725, 4853, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_195 :
    b6sh_07a_odBoxOk 3
      ⟨4853, 4981, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_196 :
    b6sh_07a_odBoxOk 3
      ⟨4981, 5109, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_197 :
    b6sh_07a_odBoxOk 3
      ⟨5109, 5237, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_198 :
    b6sh_07a_odBoxOk 3
      ⟨5237, 5493, 256, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_199 :
    b6sh_07a_odBoxOk 3
      ⟨5493, 5749, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_200 :
    b6sh_07a_odBoxOk 3
      ⟨5749, 6005, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_201 :
    b6sh_07a_odBoxOk 3
      ⟨6005, 6261, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_202 :
    b6sh_07a_odBoxOk 3
      ⟨6261, 6517, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_203 :
    b6sh_07a_odBoxOk 3
      ⟨6517, 6773, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_204 :
    b6sh_07a_odBoxOk 3
      ⟨6773, 7029, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_205 :
    b6sh_07a_odBoxOk 3
      ⟨7029, 7285, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_206 :
    b6sh_07a_odBoxOk 3
      ⟨7285, 7541, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_207 :
    b6sh_07a_odBoxOk 3
      ⟨7541, 7797, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_208 :
    b6sh_07a_odBoxOk 3
      ⟨7797, 8053, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_209 :
    b6sh_07a_odBoxOk 3
      ⟨8053, 8309, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_210 :
    b6sh_07a_odBoxOk 3
      ⟨8309, 8565, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_211 :
    b6sh_07a_odBoxOk 3
      ⟨8565, 8821, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_212 :
    b6sh_07a_odBoxOk 3
      ⟨8821, 9333, 256, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_213 :
    b6sh_07a_odBoxOk 3
      ⟨9333, 9845, 256, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_214 :
    b6sh_07a_odBoxOk 3
      ⟨9845, 10357, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_215 :
    b6sh_07a_odBoxOk 3
      ⟨10357, 10869, 256, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_216 :
    b6sh_07a_odBoxOk 3
      ⟨10869, 11381, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_217 :
    b6sh_07a_odBoxOk 3
      ⟨22762, 23669, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_218 :
    b6sh_07a_odBoxOk 3
      ⟨23669, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07a_pPos b6sh_07a_pNeg b6sh_07a_pPosCol b6sh_07a_pNegCol
      20694 20701 55910 55920 40000 3
      48 1
      1269 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07a_pPos b6sh_07a_pNeg b6sh_07a_pPosCol b6sh_07a_pNegCol
      20694 20701 55910 55920 40000 3
      48 1
      4 1 (b6sh_07a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_59 <|
  hr
private theorem b6sh_07a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07a_pPos b6sh_07a_pNeg b6sh_07a_pPosCol b6sh_07a_pNegCol
      20694 20701 55910 55920 40000 3
      48 1
      2025 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07a_pPos b6sh_07a_pNeg b6sh_07a_pPosCol b6sh_07a_pNegCol
      20694 20701 55910 55920 40000 3
      48 1
      1269 256 (b6sh_07a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_119 <|
  hr
private theorem b6sh_07a_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07a_pPos b6sh_07a_pNeg b6sh_07a_pPosCol b6sh_07a_pNegCol
      20694 20701 55910 55920 40000 3
      48 1
      3253 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07a_pPos b6sh_07a_pNeg b6sh_07a_pPosCol b6sh_07a_pNegCol
      20694 20701 55910 55920 40000 3
      48 1
      2025 256 (b6sh_07a_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_179 <|
  hr
private theorem b6sh_07a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07a_pPos b6sh_07a_pNeg b6sh_07a_pPosCol b6sh_07a_pNegCol
      20694 20701 55910 55920 40000 3
      48 1
      3253 256 b6sh_07a_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07a_od3_218 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_07a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07a_pPos b6sh_07a_pNeg b6sh_07a_pPosCol b6sh_07a_pNegCol
      20694 20701 55910 55920 40000 3
      48 1
      4 1 b6sh_07a_od3_boxes = true :=
  b6sh_07a_od3_ok_s0 <|
  b6sh_07a_od3_ok_s1 <|
  b6sh_07a_od3_ok_s2 <|
  b6sh_07a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
