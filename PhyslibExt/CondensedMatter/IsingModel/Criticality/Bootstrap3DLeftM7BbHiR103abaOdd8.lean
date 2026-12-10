/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR103abaCore

/-!
# Mixed Odd Chunk 8 for `[0.514625,0.515]x[1.365,1.365375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m7hr1_03aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr1_03aba_od8_0 :
    m7hr1_03aba_odBoxOk 8
      ⟨72, 73, 8, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_1 :
    m7hr1_03aba_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_2 :
    m7hr1_03aba_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_3 :
    m7hr1_03aba_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_4 :
    m7hr1_03aba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_5 :
    m7hr1_03aba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_6 :
    m7hr1_03aba_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_7 :
    m7hr1_03aba_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_8 :
    m7hr1_03aba_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_9 :
    m7hr1_03aba_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_10 :
    m7hr1_03aba_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_11 :
    m7hr1_03aba_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_12 :
    m7hr1_03aba_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_13 :
    m7hr1_03aba_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_14 :
    m7hr1_03aba_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_15 :
    m7hr1_03aba_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_16 :
    m7hr1_03aba_odBoxOk 8
      ⟨644, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_17 :
    m7hr1_03aba_odBoxOk 8
      ⟨645, 646, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_18 :
    m7hr1_03aba_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_19 :
    m7hr1_03aba_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_20 :
    m7hr1_03aba_odBoxOk 8
      ⟨648, 649, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_21 :
    m7hr1_03aba_odBoxOk 8
      ⟨1298, 1299, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_22 :
    m7hr1_03aba_odBoxOk 8
      ⟨1299, 1300, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_23 :
    m7hr1_03aba_odBoxOk 8
      ⟨1300, 1301, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_24 :
    m7hr1_03aba_odBoxOk 8
      ⟨1301, 1302, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_25 :
    m7hr1_03aba_odBoxOk 8
      ⟨1302, 1303, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_26 :
    m7hr1_03aba_odBoxOk 8
      ⟨1303, 1304, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_27 :
    m7hr1_03aba_odBoxOk 8
      ⟨1304, 1305, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_28 :
    m7hr1_03aba_odBoxOk 8
      ⟨1305, 1306, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_29 :
    m7hr1_03aba_odBoxOk 8
      ⟨1306, 1307, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_30 :
    m7hr1_03aba_odBoxOk 8
      ⟨1307, 1309, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_31 :
    m7hr1_03aba_odBoxOk 8
      ⟨1309, 1311, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_32 :
    m7hr1_03aba_odBoxOk 8
      ⟨1311, 1313, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_33 :
    m7hr1_03aba_odBoxOk 8
      ⟨1313, 1315, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_34 :
    m7hr1_03aba_odBoxOk 8
      ⟨1315, 1317, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_35 :
    m7hr1_03aba_odBoxOk 8
      ⟨1317, 1321, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_36 :
    m7hr1_03aba_odBoxOk 8
      ⟨1321, 1325, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_37 :
    m7hr1_03aba_odBoxOk 8
      ⟨1325, 1329, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_38 :
    m7hr1_03aba_odBoxOk 8
      ⟨1329, 1333, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_39 :
    m7hr1_03aba_odBoxOk 8
      ⟨1333, 1337, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_40 :
    m7hr1_03aba_odBoxOk 8
      ⟨1337, 1341, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_41 :
    m7hr1_03aba_odBoxOk 8
      ⟨1341, 1345, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_42 :
    m7hr1_03aba_odBoxOk 8
      ⟨1345, 1353, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_43 :
    m7hr1_03aba_odBoxOk 8
      ⟨1353, 1361, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_44 :
    m7hr1_03aba_odBoxOk 8
      ⟨1361, 1369, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_45 :
    m7hr1_03aba_odBoxOk 8
      ⟨1369, 1377, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_46 :
    m7hr1_03aba_odBoxOk 8
      ⟨1377, 1385, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_47 :
    m7hr1_03aba_odBoxOk 8
      ⟨1385, 1393, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_48 :
    m7hr1_03aba_odBoxOk 8
      ⟨1393, 1401, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_49 :
    m7hr1_03aba_odBoxOk 8
      ⟨1401, 1409, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_50 :
    m7hr1_03aba_odBoxOk 8
      ⟨1409, 1417, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_51 :
    m7hr1_03aba_odBoxOk 8
      ⟨1417, 1425, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_52 :
    m7hr1_03aba_odBoxOk 8
      ⟨1425, 1433, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_53 :
    m7hr1_03aba_odBoxOk 8
      ⟨1433, 1441, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_54 :
    m7hr1_03aba_odBoxOk 8
      ⟨1441, 1449, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_55 :
    m7hr1_03aba_odBoxOk 8
      ⟨1449, 1457, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_56 :
    m7hr1_03aba_odBoxOk 8
      ⟨1457, 1465, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_57 :
    m7hr1_03aba_odBoxOk 8
      ⟨1465, 1473, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_58 :
    m7hr1_03aba_odBoxOk 8
      ⟨1473, 1481, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_59 :
    m7hr1_03aba_odBoxOk 8
      ⟨1481, 1497, 128, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_60 :
    m7hr1_03aba_odBoxOk 8
      ⟨1497, 1513, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_61 :
    m7hr1_03aba_odBoxOk 8
      ⟨1513, 1529, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_62 :
    m7hr1_03aba_odBoxOk 8
      ⟨1529, 1545, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_63 :
    m7hr1_03aba_odBoxOk 8
      ⟨1545, 1561, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_64 :
    m7hr1_03aba_odBoxOk 8
      ⟨1561, 1577, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_65 :
    m7hr1_03aba_odBoxOk 8
      ⟨1577, 1593, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_66 :
    m7hr1_03aba_odBoxOk 8
      ⟨1593, 1609, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_67 :
    m7hr1_03aba_odBoxOk 8
      ⟨1609, 1625, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_68 :
    m7hr1_03aba_odBoxOk 8
      ⟨1625, 1641, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_69 :
    m7hr1_03aba_odBoxOk 8
      ⟨1641, 1657, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_70 :
    m7hr1_03aba_odBoxOk 8
      ⟨1657, 1673, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_71 :
    m7hr1_03aba_odBoxOk 8
      ⟨1673, 1689, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_72 :
    m7hr1_03aba_odBoxOk 8
      ⟨1689, 1705, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_73 :
    m7hr1_03aba_odBoxOk 8
      ⟨1705, 1721, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_74 :
    m7hr1_03aba_odBoxOk 8
      ⟨1721, 1737, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_75 :
    m7hr1_03aba_odBoxOk 8
      ⟨1737, 1753, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_76 :
    m7hr1_03aba_odBoxOk 8
      ⟨1753, 1785, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_77 :
    m7hr1_03aba_odBoxOk 8
      ⟨1785, 1817, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_78 :
    m7hr1_03aba_odBoxOk 8
      ⟨1817, 1849, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_79 :
    m7hr1_03aba_odBoxOk 8
      ⟨1849, 1881, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_80 :
    m7hr1_03aba_odBoxOk 8
      ⟨1881, 1913, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_81 :
    m7hr1_03aba_odBoxOk 8
      ⟨1913, 1945, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_82 :
    m7hr1_03aba_odBoxOk 8
      ⟨1945, 1977, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_83 :
    m7hr1_03aba_odBoxOk 8
      ⟨1977, 2009, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_84 :
    m7hr1_03aba_odBoxOk 8
      ⟨2009, 2041, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_85 :
    m7hr1_03aba_odBoxOk 8
      ⟨2041, 2073, 128, 33, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_86 :
    m7hr1_03aba_odBoxOk 8
      ⟨2073, 2137, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_87 :
    m7hr1_03aba_odBoxOk 8
      ⟨2137, 2201, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_88 :
    m7hr1_03aba_odBoxOk 8
      ⟨2201, 2265, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_89 :
    m7hr1_03aba_odBoxOk 8
      ⟨2265, 2329, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_90 :
    m7hr1_03aba_odBoxOk 8
      ⟨2329, 2393, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_91 :
    m7hr1_03aba_odBoxOk 8
      ⟨2393, 2457, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_92 :
    m7hr1_03aba_odBoxOk 8
      ⟨2457, 2521, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_93 :
    m7hr1_03aba_odBoxOk 8
      ⟨2521, 2585, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_94 :
    m7hr1_03aba_odBoxOk 8
      ⟨2585, 2649, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_95 :
    m7hr1_03aba_odBoxOk 8
      ⟨2649, 2777, 128, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_96 :
    m7hr1_03aba_odBoxOk 8
      ⟨2777, 2905, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_97 :
    m7hr1_03aba_odBoxOk 8
      ⟨2905, 3033, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_98 :
    m7hr1_03aba_odBoxOk 8
      ⟨3033, 3161, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_99 :
    m7hr1_03aba_odBoxOk 8
      ⟨3161, 3289, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_100 :
    m7hr1_03aba_odBoxOk 8
      ⟨3289, 3417, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_101 :
    m7hr1_03aba_odBoxOk 8
      ⟨3417, 3545, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_102 :
    m7hr1_03aba_odBoxOk 8
      ⟨3545, 3673, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_103 :
    m7hr1_03aba_odBoxOk 8
      ⟨3673, 3801, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_104 :
    m7hr1_03aba_odBoxOk 8
      ⟨3801, 4057, 128, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_105 :
    m7hr1_03aba_odBoxOk 8
      ⟨4057, 4313, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_106 :
    m7hr1_03aba_odBoxOk 8
      ⟨4313, 4569, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_107 :
    m7hr1_03aba_odBoxOk 8
      ⟨4569, 4825, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_108 :
    m7hr1_03aba_odBoxOk 8
      ⟨4825, 5081, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_109 :
    m7hr1_03aba_odBoxOk 8
      ⟨5081, 5337, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_110 :
    m7hr1_03aba_odBoxOk 8
      ⟨5337, 5593, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_111 :
    m7hr1_03aba_odBoxOk 8
      ⟨5593, 5849, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_112 :
    m7hr1_03aba_odBoxOk 8
      ⟨5849, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 8
      48 1
      1497 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 8
      48 1
      9 1 (m7hr1_03aba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_59 <|
  hr
private theorem m7hr1_03aba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 8
      48 1
      1497 128 m7hr1_03aba_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od8_112 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr1_03aba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 8
      48 1
      9 1 m7hr1_03aba_od8_boxes = true :=
  m7hr1_03aba_od8_ok_s0 <|
  m7hr1_03aba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
