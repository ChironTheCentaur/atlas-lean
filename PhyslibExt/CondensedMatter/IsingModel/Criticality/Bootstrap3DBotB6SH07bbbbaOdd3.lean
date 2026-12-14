/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SH07bbbbaCore

/-!
# Mixed Odd Chunk 3 for `[0.517656,0.5177]x[1.397875,1.397938]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6sh_07bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sh_07bbbba_od3_0 :
    b6sh_07bbbba_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_1 :
    b6sh_07bbbba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_2 :
    b6sh_07bbbba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_3 :
    b6sh_07bbbba_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_4 :
    b6sh_07bbbba_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_5 :
    b6sh_07bbbba_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_6 :
    b6sh_07bbbba_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_7 :
    b6sh_07bbbba_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_8 :
    b6sh_07bbbba_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_9 :
    b6sh_07bbbba_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_10 :
    b6sh_07bbbba_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_11 :
    b6sh_07bbbba_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_12 :
    b6sh_07bbbba_odBoxOk 3
      ⟨140, 141, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_13 :
    b6sh_07bbbba_odBoxOk 3
      ⟨141, 142, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_14 :
    b6sh_07bbbba_odBoxOk 3
      ⟨142, 143, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_15 :
    b6sh_07bbbba_odBoxOk 3
      ⟨143, 144, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_16 :
    b6sh_07bbbba_odBoxOk 3
      ⟨288, 289, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_17 :
    b6sh_07bbbba_odBoxOk 3
      ⟨578, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_18 :
    b6sh_07bbbba_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_19 :
    b6sh_07bbbba_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_20 :
    b6sh_07bbbba_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_21 :
    b6sh_07bbbba_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_22 :
    b6sh_07bbbba_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_23 :
    b6sh_07bbbba_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_24 :
    b6sh_07bbbba_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_25 :
    b6sh_07bbbba_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_26 :
    b6sh_07bbbba_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_27 :
    b6sh_07bbbba_odBoxOk 3
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_28 :
    b6sh_07bbbba_odBoxOk 3
      ⟨589, 590, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_29 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1180, 1181, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_30 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1181, 1182, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_31 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_32 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_33 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1184, 1185, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_34 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_35 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2372, 2373, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_36 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2373, 2374, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_37 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2374, 2375, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_38 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2375, 2376, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_39 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2376, 2377, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_40 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2377, 2378, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_41 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2378, 2379, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_42 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2379, 2380, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_43 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2380, 2381, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_44 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2381, 2382, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_45 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1191, 1192, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_46 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1192, 1193, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_47 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1193, 1194, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_48 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1194, 1195, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_49 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1195, 1196, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_50 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1196, 1197, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_51 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1197, 1199, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_52 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1199, 1201, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_53 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_54 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_55 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_56 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1207, 1209, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_57 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1209, 1211, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_58 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1211, 1215, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_59 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1215, 1219, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_60 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1219, 1223, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_61 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1223, 1227, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_62 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1227, 1231, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_63 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1231, 1235, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_64 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1235, 1239, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_65 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1239, 1243, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_66 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1243, 1251, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_67 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1251, 1259, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_68 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1259, 1267, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_69 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1267, 1275, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_70 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1275, 1283, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_71 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1283, 1291, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_72 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1291, 1299, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_73 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1299, 1307, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_74 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1307, 1315, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_75 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1315, 1323, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_76 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1323, 1331, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_77 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1331, 1339, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_78 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1339, 1355, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_79 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1355, 1371, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_80 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1371, 1387, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_81 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1387, 1403, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_82 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1403, 1419, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_83 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1419, 1435, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_84 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1435, 1451, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_85 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1451, 1467, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_86 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1467, 1483, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_87 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1483, 1499, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_88 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1499, 1515, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_89 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1515, 1531, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_90 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1531, 1547, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_91 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1547, 1563, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_92 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1563, 1579, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_93 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1579, 1595, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_94 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1595, 1611, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_95 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1611, 1627, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_96 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1627, 1643, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_97 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1643, 1659, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_98 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1659, 1675, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_99 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1675, 1691, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_100 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1691, 1707, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_101 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1707, 1723, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_102 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1723, 1739, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_103 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1739, 1755, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_104 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1755, 1771, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_105 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1771, 1787, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_106 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1787, 1803, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_107 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1803, 1819, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_108 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1819, 1835, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_109 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1835, 1851, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_110 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1851, 1867, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_111 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1867, 1883, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_112 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1883, 1899, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_113 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1899, 1915, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_114 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1915, 1923, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_115 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1923, 1931, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_116 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1931, 1939, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_117 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1939, 1947, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_118 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1947, 1955, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_119 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1955, 1963, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_120 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1963, 1971, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_121 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1971, 1979, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_122 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1979, 1987, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_123 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1987, 1995, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_124 :
    b6sh_07bbbba_odBoxOk 3
      ⟨1995, 2003, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_125 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2003, 2011, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_126 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2011, 2019, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_127 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2019, 2023, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_128 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2023, 2027, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_129 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2027, 2031, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_130 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2031, 2035, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_131 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2035, 2039, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_132 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2039, 2043, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_133 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2043, 2047, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_134 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2047, 2051, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_135 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2051, 2055, 256, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_136 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2055, 2059, 256, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_137 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2059, 2063, 256, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_138 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2063, 2067, 256, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_139 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2067, 2071, 256, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_140 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2071, 2075, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_141 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2075, 2079, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_142 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2079, 2083, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_143 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2083, 2087, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_144 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2087, 2091, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_145 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2091, 2095, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_146 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2095, 2099, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_147 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2099, 2103, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_148 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2103, 2111, 256, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_149 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2111, 2119, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_150 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2119, 2127, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_151 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2127, 2135, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_152 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2135, 2143, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_153 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2143, 2151, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_154 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2151, 2159, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_155 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2159, 2167, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_156 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2167, 2175, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_157 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2175, 2191, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_158 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2191, 2207, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_159 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2207, 2223, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_160 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2223, 2239, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_161 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2239, 2255, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_162 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2255, 2271, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_163 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2271, 2287, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_164 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2287, 2303, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_165 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2303, 2319, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_166 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2319, 2335, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_167 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2335, 2351, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_168 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2351, 2383, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_169 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2383, 2415, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_170 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2415, 2447, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_171 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2447, 2479, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_172 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2479, 2511, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_173 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2511, 2543, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_174 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2543, 2575, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_175 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2575, 2607, 256, 38, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_176 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2607, 2639, 256, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_177 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2639, 2671, 256, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_178 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2671, 2703, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_179 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2703, 2735, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_180 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2735, 2767, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_181 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2767, 2831, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_182 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2831, 2895, 256, 37, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_183 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2895, 2959, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_184 :
    b6sh_07bbbba_odBoxOk 3
      ⟨2959, 3023, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_185 :
    b6sh_07bbbba_odBoxOk 3
      ⟨3023, 3087, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_186 :
    b6sh_07bbbba_odBoxOk 3
      ⟨3087, 3151, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_187 :
    b6sh_07bbbba_odBoxOk 3
      ⟨3151, 3215, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_188 :
    b6sh_07bbbba_odBoxOk 3
      ⟨3215, 3279, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_189 :
    b6sh_07bbbba_odBoxOk 3
      ⟨3279, 3343, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_190 :
    b6sh_07bbbba_odBoxOk 3
      ⟨3343, 3407, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_191 :
    b6sh_07bbbba_odBoxOk 3
      ⟨3407, 3471, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_192 :
    b6sh_07bbbba_odBoxOk 3
      ⟨3471, 3535, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_193 :
    b6sh_07bbbba_odBoxOk 3
      ⟨3535, 3599, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_194 :
    b6sh_07bbbba_odBoxOk 3
      ⟨3599, 3727, 256, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_195 :
    b6sh_07bbbba_odBoxOk 3
      ⟨3727, 3855, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_196 :
    b6sh_07bbbba_odBoxOk 3
      ⟨3855, 3983, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_197 :
    b6sh_07bbbba_odBoxOk 3
      ⟨3983, 4111, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_198 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4111, 4239, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_199 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4239, 4367, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_200 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4367, 4495, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_201 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4495, 4623, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_202 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4623, 4751, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_203 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4751, 4879, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_204 :
    b6sh_07bbbba_odBoxOk 3
      ⟨4879, 5007, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_205 :
    b6sh_07bbbba_odBoxOk 3
      ⟨5007, 5135, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_206 :
    b6sh_07bbbba_odBoxOk 3
      ⟨5135, 5263, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_207 :
    b6sh_07bbbba_odBoxOk 3
      ⟨5263, 5519, 256, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_208 :
    b6sh_07bbbba_odBoxOk 3
      ⟨5519, 5775, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_209 :
    b6sh_07bbbba_odBoxOk 3
      ⟨5775, 6031, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_210 :
    b6sh_07bbbba_odBoxOk 3
      ⟨6031, 6287, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_211 :
    b6sh_07bbbba_odBoxOk 3
      ⟨6287, 6543, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_212 :
    b6sh_07bbbba_odBoxOk 3
      ⟨6543, 6799, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_213 :
    b6sh_07bbbba_odBoxOk 3
      ⟨6799, 7055, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_214 :
    b6sh_07bbbba_odBoxOk 3
      ⟨7055, 7311, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_215 :
    b6sh_07bbbba_odBoxOk 3
      ⟨7311, 7567, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_216 :
    b6sh_07bbbba_odBoxOk 3
      ⟨7567, 7823, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_217 :
    b6sh_07bbbba_odBoxOk 3
      ⟨7823, 8079, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_218 :
    b6sh_07bbbba_odBoxOk 3
      ⟨8079, 8335, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_219 :
    b6sh_07bbbba_odBoxOk 3
      ⟨8335, 8591, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_220 :
    b6sh_07bbbba_odBoxOk 3
      ⟨8591, 8847, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_221 :
    b6sh_07bbbba_odBoxOk 3
      ⟨8847, 9359, 256, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_222 :
    b6sh_07bbbba_odBoxOk 3
      ⟨9359, 9871, 256, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_223 :
    b6sh_07bbbba_odBoxOk 3
      ⟨9871, 10383, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_224 :
    b6sh_07bbbba_odBoxOk 3
      ⟨10383, 10895, 256, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_225 :
    b6sh_07bbbba_odBoxOk 3
      ⟨10895, 11407, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_226 :
    b6sh_07bbbba_odBoxOk 3
      ⟨22814, 23695, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_227 :
    b6sh_07bbbba_odBoxOk 3
      ⟨23695, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sh_07bbbba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 3
      48 1
      1219 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 3
      48 1
      4 1 (b6sh_07bbbba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_59 <|
  hr
private theorem b6sh_07bbbba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 3
      48 1
      1963 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 3
      48 1
      1219 256 (b6sh_07bbbba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_119 <|
  hr
private theorem b6sh_07bbbba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 3
      48 1
      2735 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 3
      48 1
      1963 256 (b6sh_07bbbba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_179 <|
  hr
private theorem b6sh_07bbbba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 3
      48 1
      2735 256 b6sh_07bbbba_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sh_07bbbba_od3_227 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sh_07bbbba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sh_07bbbba_pPos b6sh_07bbbba_pNeg b6sh_07bbbba_pPosCol b6sh_07bbbba_pNegCol
      82825 82832 223660 223670 160000 3
      48 1
      4 1 b6sh_07bbbba_od3_boxes = true :=
  b6sh_07bbbba_od3_ok_s0 <|
  b6sh_07bbbba_od3_ok_s1 <|
  b6sh_07bbbba_od3_ok_s2 <|
  b6sh_07bbbba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
