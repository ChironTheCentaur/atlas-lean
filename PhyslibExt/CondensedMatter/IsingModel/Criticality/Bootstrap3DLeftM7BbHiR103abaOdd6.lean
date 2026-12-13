/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR103abaCore

/-!
# Mixed Odd Chunk 6 for `[0.514625,0.515]x[1.365,1.365375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7hr1_03aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr1_03aba_od6_0 :
    m7hr1_03aba_odBoxOk 6
      ⟨56, 57, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_1 :
    m7hr1_03aba_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_2 :
    m7hr1_03aba_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_3 :
    m7hr1_03aba_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_4 :
    m7hr1_03aba_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_5 :
    m7hr1_03aba_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_6 :
    m7hr1_03aba_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_7 :
    m7hr1_03aba_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_8 :
    m7hr1_03aba_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_9 :
    m7hr1_03aba_odBoxOk 6
      ⟨243, 244, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_10 :
    m7hr1_03aba_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_11 :
    m7hr1_03aba_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_12 :
    m7hr1_03aba_odBoxOk 6
      ⟨490, 491, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_13 :
    m7hr1_03aba_odBoxOk 6
      ⟨982, 983, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_14 :
    m7hr1_03aba_odBoxOk 6
      ⟨983, 984, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_15 :
    m7hr1_03aba_odBoxOk 6
      ⟨984, 985, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_16 :
    m7hr1_03aba_odBoxOk 6
      ⟨985, 986, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_17 :
    m7hr1_03aba_odBoxOk 6
      ⟨986, 987, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_18 :
    m7hr1_03aba_odBoxOk 6
      ⟨987, 988, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_19 :
    m7hr1_03aba_odBoxOk 6
      ⟨988, 989, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_20 :
    m7hr1_03aba_odBoxOk 6
      ⟨989, 991, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_21 :
    m7hr1_03aba_odBoxOk 6
      ⟨991, 993, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_22 :
    m7hr1_03aba_odBoxOk 6
      ⟨993, 995, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_23 :
    m7hr1_03aba_odBoxOk 6
      ⟨995, 997, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_24 :
    m7hr1_03aba_odBoxOk 6
      ⟨997, 1001, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_25 :
    m7hr1_03aba_odBoxOk 6
      ⟨1001, 1005, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_26 :
    m7hr1_03aba_odBoxOk 6
      ⟨1005, 1009, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_27 :
    m7hr1_03aba_odBoxOk 6
      ⟨1009, 1013, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_28 :
    m7hr1_03aba_odBoxOk 6
      ⟨1013, 1021, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_29 :
    m7hr1_03aba_odBoxOk 6
      ⟨1021, 1029, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_30 :
    m7hr1_03aba_odBoxOk 6
      ⟨1029, 1037, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_31 :
    m7hr1_03aba_odBoxOk 6
      ⟨1037, 1045, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_32 :
    m7hr1_03aba_odBoxOk 6
      ⟨1045, 1053, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_33 :
    m7hr1_03aba_odBoxOk 6
      ⟨1053, 1061, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_34 :
    m7hr1_03aba_odBoxOk 6
      ⟨1061, 1069, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_35 :
    m7hr1_03aba_odBoxOk 6
      ⟨1069, 1077, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_36 :
    m7hr1_03aba_odBoxOk 6
      ⟨1077, 1093, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_37 :
    m7hr1_03aba_odBoxOk 6
      ⟨1093, 1109, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_38 :
    m7hr1_03aba_odBoxOk 6
      ⟨1109, 1125, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_39 :
    m7hr1_03aba_odBoxOk 6
      ⟨1125, 1141, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_40 :
    m7hr1_03aba_odBoxOk 6
      ⟨1141, 1157, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_41 :
    m7hr1_03aba_odBoxOk 6
      ⟨1157, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_42 :
    m7hr1_03aba_odBoxOk 6
      ⟨1173, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_43 :
    m7hr1_03aba_odBoxOk 6
      ⟨1189, 1205, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_44 :
    m7hr1_03aba_odBoxOk 6
      ⟨1205, 1221, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_45 :
    m7hr1_03aba_odBoxOk 6
      ⟨1221, 1237, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_46 :
    m7hr1_03aba_odBoxOk 6
      ⟨1237, 1253, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_47 :
    m7hr1_03aba_odBoxOk 6
      ⟨1253, 1269, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_48 :
    m7hr1_03aba_odBoxOk 6
      ⟨1269, 1285, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_49 :
    m7hr1_03aba_odBoxOk 6
      ⟨1285, 1301, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_50 :
    m7hr1_03aba_odBoxOk 6
      ⟨1301, 1317, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_51 :
    m7hr1_03aba_odBoxOk 6
      ⟨1317, 1333, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_52 :
    m7hr1_03aba_odBoxOk 6
      ⟨1333, 1349, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_53 :
    m7hr1_03aba_odBoxOk 6
      ⟨1349, 1365, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_54 :
    m7hr1_03aba_odBoxOk 6
      ⟨1365, 1381, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_55 :
    m7hr1_03aba_odBoxOk 6
      ⟨1381, 1397, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_56 :
    m7hr1_03aba_odBoxOk 6
      ⟨1397, 1413, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_57 :
    m7hr1_03aba_odBoxOk 6
      ⟨1413, 1421, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_58 :
    m7hr1_03aba_odBoxOk 6
      ⟨1421, 1429, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_59 :
    m7hr1_03aba_odBoxOk 6
      ⟨1429, 1437, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_60 :
    m7hr1_03aba_odBoxOk 6
      ⟨1437, 1445, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_61 :
    m7hr1_03aba_odBoxOk 6
      ⟨1445, 1453, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_62 :
    m7hr1_03aba_odBoxOk 6
      ⟨1453, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_63 :
    m7hr1_03aba_odBoxOk 6
      ⟨1461, 1469, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_64 :
    m7hr1_03aba_odBoxOk 6
      ⟨1469, 1477, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_65 :
    m7hr1_03aba_odBoxOk 6
      ⟨1477, 1485, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_66 :
    m7hr1_03aba_odBoxOk 6
      ⟨1485, 1493, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_67 :
    m7hr1_03aba_odBoxOk 6
      ⟨1493, 1501, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_68 :
    m7hr1_03aba_odBoxOk 6
      ⟨1501, 1509, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_69 :
    m7hr1_03aba_odBoxOk 6
      ⟨1509, 1517, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_70 :
    m7hr1_03aba_odBoxOk 6
      ⟨1517, 1525, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_71 :
    m7hr1_03aba_odBoxOk 6
      ⟨1525, 1533, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_72 :
    m7hr1_03aba_odBoxOk 6
      ⟨1533, 1541, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_73 :
    m7hr1_03aba_odBoxOk 6
      ⟨1541, 1549, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_74 :
    m7hr1_03aba_odBoxOk 6
      ⟨1549, 1557, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_75 :
    m7hr1_03aba_odBoxOk 6
      ⟨1557, 1565, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_76 :
    m7hr1_03aba_odBoxOk 6
      ⟨1565, 1573, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_77 :
    m7hr1_03aba_odBoxOk 6
      ⟨1573, 1589, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_78 :
    m7hr1_03aba_odBoxOk 6
      ⟨1589, 1605, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_79 :
    m7hr1_03aba_odBoxOk 6
      ⟨1605, 1621, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_80 :
    m7hr1_03aba_odBoxOk 6
      ⟨1621, 1637, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_81 :
    m7hr1_03aba_odBoxOk 6
      ⟨1637, 1653, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_82 :
    m7hr1_03aba_odBoxOk 6
      ⟨1653, 1669, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_83 :
    m7hr1_03aba_odBoxOk 6
      ⟨1669, 1685, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_84 :
    m7hr1_03aba_odBoxOk 6
      ⟨1685, 1701, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_85 :
    m7hr1_03aba_odBoxOk 6
      ⟨1701, 1733, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_86 :
    m7hr1_03aba_odBoxOk 6
      ⟨1733, 1765, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_87 :
    m7hr1_03aba_odBoxOk 6
      ⟨1765, 1797, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_88 :
    m7hr1_03aba_odBoxOk 6
      ⟨1797, 1829, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_89 :
    m7hr1_03aba_odBoxOk 6
      ⟨1829, 1861, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_90 :
    m7hr1_03aba_odBoxOk 6
      ⟨1861, 1893, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_91 :
    m7hr1_03aba_odBoxOk 6
      ⟨1893, 1925, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_92 :
    m7hr1_03aba_odBoxOk 6
      ⟨1925, 1957, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_93 :
    m7hr1_03aba_odBoxOk 6
      ⟨1957, 1989, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_94 :
    m7hr1_03aba_odBoxOk 6
      ⟨1989, 2053, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_95 :
    m7hr1_03aba_odBoxOk 6
      ⟨2053, 2117, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_96 :
    m7hr1_03aba_odBoxOk 6
      ⟨2117, 2181, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_97 :
    m7hr1_03aba_odBoxOk 6
      ⟨2181, 2245, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_98 :
    m7hr1_03aba_odBoxOk 6
      ⟨2245, 2309, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_99 :
    m7hr1_03aba_odBoxOk 6
      ⟨2309, 2373, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_100 :
    m7hr1_03aba_odBoxOk 6
      ⟨2373, 2437, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_101 :
    m7hr1_03aba_odBoxOk 6
      ⟨2437, 2501, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_102 :
    m7hr1_03aba_odBoxOk 6
      ⟨2501, 2565, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_103 :
    m7hr1_03aba_odBoxOk 6
      ⟨2565, 2693, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_104 :
    m7hr1_03aba_odBoxOk 6
      ⟨2693, 2821, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_105 :
    m7hr1_03aba_odBoxOk 6
      ⟨2821, 2949, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_106 :
    m7hr1_03aba_odBoxOk 6
      ⟨2949, 3077, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_107 :
    m7hr1_03aba_odBoxOk 6
      ⟨3077, 3205, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_108 :
    m7hr1_03aba_odBoxOk 6
      ⟨3205, 3333, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_109 :
    m7hr1_03aba_odBoxOk 6
      ⟨3333, 3461, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_110 :
    m7hr1_03aba_odBoxOk 6
      ⟨3461, 3589, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_111 :
    m7hr1_03aba_odBoxOk 6
      ⟨3589, 3717, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_112 :
    m7hr1_03aba_odBoxOk 6
      ⟨3717, 3973, 128, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_113 :
    m7hr1_03aba_odBoxOk 6
      ⟨3973, 4229, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_114 :
    m7hr1_03aba_odBoxOk 6
      ⟨4229, 4485, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_115 :
    m7hr1_03aba_odBoxOk 6
      ⟨4485, 4741, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_116 :
    m7hr1_03aba_odBoxOk 6
      ⟨4741, 4997, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_117 :
    m7hr1_03aba_odBoxOk 6
      ⟨4997, 5253, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_118 :
    m7hr1_03aba_odBoxOk 6
      ⟨5253, 5509, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_119 :
    m7hr1_03aba_odBoxOk 6
      ⟨5509, 5765, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_120 :
    m7hr1_03aba_odBoxOk 6
      ⟨5765, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 6
      48 1
      1437 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 6
      48 1
      7 1 (m7hr1_03aba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_59 <|
  hr
private theorem m7hr1_03aba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 6
      48 1
      5765 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 6
      48 1
      1437 128 (m7hr1_03aba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_119 <|
  hr
private theorem m7hr1_03aba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 6
      48 1
      5765 128 m7hr1_03aba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aba_od6_120 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr1_03aba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aba_pPos m7hr1_03aba_pNeg m7hr1_03aba_pPosCol m7hr1_03aba_pNegCol
      4117 4120 10920 10923 8000 6
      48 1
      7 1 m7hr1_03aba_od6_boxes = true :=
  m7hr1_03aba_od6_ok_s0 <|
  m7hr1_03aba_od6_ok_s1 <|
  m7hr1_03aba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
