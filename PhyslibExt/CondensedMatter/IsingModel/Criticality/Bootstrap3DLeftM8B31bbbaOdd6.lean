/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B31bbbaCore

/-!
# Mixed Odd Chunk 6 for `[0.5165,0.517]x[1.35875,1.359375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m8b_31bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_31bbba_od6_0 :
    m8b_31bbba_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_1 :
    m8b_31bbba_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_2 :
    m8b_31bbba_odBoxOk 6
      ⟨114, 115, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_3 :
    m8b_31bbba_odBoxOk 6
      ⟨230, 231, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_4 :
    m8b_31bbba_odBoxOk 6
      ⟨231, 232, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_5 :
    m8b_31bbba_odBoxOk 6
      ⟨232, 233, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_6 :
    m8b_31bbba_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_7 :
    m8b_31bbba_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_8 :
    m8b_31bbba_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_9 :
    m8b_31bbba_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_10 :
    m8b_31bbba_odBoxOk 6
      ⟨237, 238, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_11 :
    m8b_31bbba_odBoxOk 6
      ⟨476, 477, 64, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_12 :
    m8b_31bbba_odBoxOk 6
      ⟨477, 478, 64, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_13 :
    m8b_31bbba_odBoxOk 6
      ⟨478, 479, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_14 :
    m8b_31bbba_odBoxOk 6
      ⟨479, 480, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_15 :
    m8b_31bbba_odBoxOk 6
      ⟨480, 481, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_16 :
    m8b_31bbba_odBoxOk 6
      ⟨481, 482, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_17 :
    m8b_31bbba_odBoxOk 6
      ⟨482, 483, 64, 41, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_18 :
    m8b_31bbba_odBoxOk 6
      ⟨966, 967, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_19 :
    m8b_31bbba_odBoxOk 6
      ⟨967, 968, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_20 :
    m8b_31bbba_odBoxOk 6
      ⟨968, 969, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_21 :
    m8b_31bbba_odBoxOk 6
      ⟨969, 970, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_22 :
    m8b_31bbba_odBoxOk 6
      ⟨970, 971, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_23 :
    m8b_31bbba_odBoxOk 6
      ⟨971, 972, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_24 :
    m8b_31bbba_odBoxOk 6
      ⟨972, 973, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_25 :
    m8b_31bbba_odBoxOk 6
      ⟨973, 974, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_26 :
    m8b_31bbba_odBoxOk 6
      ⟨974, 975, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_27 :
    m8b_31bbba_odBoxOk 6
      ⟨975, 976, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_28 :
    m8b_31bbba_odBoxOk 6
      ⟨976, 977, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_29 :
    m8b_31bbba_odBoxOk 6
      ⟨977, 978, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_30 :
    m8b_31bbba_odBoxOk 6
      ⟨978, 979, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_31 :
    m8b_31bbba_odBoxOk 6
      ⟨979, 981, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_32 :
    m8b_31bbba_odBoxOk 6
      ⟨981, 983, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_33 :
    m8b_31bbba_odBoxOk 6
      ⟨983, 985, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_34 :
    m8b_31bbba_odBoxOk 6
      ⟨985, 987, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_35 :
    m8b_31bbba_odBoxOk 6
      ⟨987, 989, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_36 :
    m8b_31bbba_odBoxOk 6
      ⟨989, 991, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_37 :
    m8b_31bbba_odBoxOk 6
      ⟨991, 993, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_38 :
    m8b_31bbba_odBoxOk 6
      ⟨993, 997, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_39 :
    m8b_31bbba_odBoxOk 6
      ⟨997, 1001, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_40 :
    m8b_31bbba_odBoxOk 6
      ⟨1001, 1005, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_41 :
    m8b_31bbba_odBoxOk 6
      ⟨1005, 1009, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_42 :
    m8b_31bbba_odBoxOk 6
      ⟨1009, 1013, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_43 :
    m8b_31bbba_odBoxOk 6
      ⟨1013, 1017, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_44 :
    m8b_31bbba_odBoxOk 6
      ⟨1017, 1021, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_45 :
    m8b_31bbba_odBoxOk 6
      ⟨1021, 1025, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_46 :
    m8b_31bbba_odBoxOk 6
      ⟨1025, 1029, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_47 :
    m8b_31bbba_odBoxOk 6
      ⟨1029, 1033, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_48 :
    m8b_31bbba_odBoxOk 6
      ⟨1033, 1037, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_49 :
    m8b_31bbba_odBoxOk 6
      ⟨1037, 1045, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_50 :
    m8b_31bbba_odBoxOk 6
      ⟨1045, 1053, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_51 :
    m8b_31bbba_odBoxOk 6
      ⟨1053, 1061, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_52 :
    m8b_31bbba_odBoxOk 6
      ⟨1061, 1069, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_53 :
    m8b_31bbba_odBoxOk 6
      ⟨1069, 1077, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_54 :
    m8b_31bbba_odBoxOk 6
      ⟨1077, 1085, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_55 :
    m8b_31bbba_odBoxOk 6
      ⟨1085, 1093, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_56 :
    m8b_31bbba_odBoxOk 6
      ⟨1093, 1101, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_57 :
    m8b_31bbba_odBoxOk 6
      ⟨1101, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_58 :
    m8b_31bbba_odBoxOk 6
      ⟨1109, 1117, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_59 :
    m8b_31bbba_odBoxOk 6
      ⟨1117, 1125, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_60 :
    m8b_31bbba_odBoxOk 6
      ⟨1125, 1133, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_61 :
    m8b_31bbba_odBoxOk 6
      ⟨1133, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_62 :
    m8b_31bbba_odBoxOk 6
      ⟨1141, 1149, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_63 :
    m8b_31bbba_odBoxOk 6
      ⟨1149, 1157, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_64 :
    m8b_31bbba_odBoxOk 6
      ⟨1157, 1165, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_65 :
    m8b_31bbba_odBoxOk 6
      ⟨1165, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_66 :
    m8b_31bbba_odBoxOk 6
      ⟨1173, 1181, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_67 :
    m8b_31bbba_odBoxOk 6
      ⟨1181, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_68 :
    m8b_31bbba_odBoxOk 6
      ⟨1189, 1197, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_69 :
    m8b_31bbba_odBoxOk 6
      ⟨1197, 1205, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_70 :
    m8b_31bbba_odBoxOk 6
      ⟨1205, 1221, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_71 :
    m8b_31bbba_odBoxOk 6
      ⟨1221, 1237, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_72 :
    m8b_31bbba_odBoxOk 6
      ⟨1237, 1253, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_73 :
    m8b_31bbba_odBoxOk 6
      ⟨1253, 1269, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_74 :
    m8b_31bbba_odBoxOk 6
      ⟨1269, 1285, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_75 :
    m8b_31bbba_odBoxOk 6
      ⟨1285, 1301, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_76 :
    m8b_31bbba_odBoxOk 6
      ⟨1301, 1317, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_77 :
    m8b_31bbba_odBoxOk 6
      ⟨1317, 1333, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_78 :
    m8b_31bbba_odBoxOk 6
      ⟨1333, 1349, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_79 :
    m8b_31bbba_odBoxOk 6
      ⟨1349, 1365, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_80 :
    m8b_31bbba_odBoxOk 6
      ⟨1365, 1381, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_81 :
    m8b_31bbba_odBoxOk 6
      ⟨1381, 1397, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_82 :
    m8b_31bbba_odBoxOk 6
      ⟨1397, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_83 :
    m8b_31bbba_odBoxOk 6
      ⟨1413, 1429, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_84 :
    m8b_31bbba_odBoxOk 6
      ⟨1429, 1445, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_85 :
    m8b_31bbba_odBoxOk 6
      ⟨1445, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_86 :
    m8b_31bbba_odBoxOk 6
      ⟨1461, 1477, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_87 :
    m8b_31bbba_odBoxOk 6
      ⟨1477, 1493, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_88 :
    m8b_31bbba_odBoxOk 6
      ⟨1493, 1509, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_89 :
    m8b_31bbba_odBoxOk 6
      ⟨1509, 1525, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_90 :
    m8b_31bbba_odBoxOk 6
      ⟨1525, 1541, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_91 :
    m8b_31bbba_odBoxOk 6
      ⟨1541, 1557, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_92 :
    m8b_31bbba_odBoxOk 6
      ⟨1557, 1573, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_93 :
    m8b_31bbba_odBoxOk 6
      ⟨1573, 1589, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_94 :
    m8b_31bbba_odBoxOk 6
      ⟨1589, 1605, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_95 :
    m8b_31bbba_odBoxOk 6
      ⟨1605, 1621, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_96 :
    m8b_31bbba_odBoxOk 6
      ⟨1621, 1637, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_97 :
    m8b_31bbba_odBoxOk 6
      ⟨1637, 1653, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_98 :
    m8b_31bbba_odBoxOk 6
      ⟨1653, 1669, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_99 :
    m8b_31bbba_odBoxOk 6
      ⟨1669, 1685, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_100 :
    m8b_31bbba_odBoxOk 6
      ⟨1685, 1701, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_101 :
    m8b_31bbba_odBoxOk 6
      ⟨1701, 1717, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_102 :
    m8b_31bbba_odBoxOk 6
      ⟨1717, 1733, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_103 :
    m8b_31bbba_odBoxOk 6
      ⟨1733, 1749, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_104 :
    m8b_31bbba_odBoxOk 6
      ⟨1749, 1765, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_105 :
    m8b_31bbba_odBoxOk 6
      ⟨1765, 1797, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_106 :
    m8b_31bbba_odBoxOk 6
      ⟨1797, 1829, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_107 :
    m8b_31bbba_odBoxOk 6
      ⟨1829, 1861, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_108 :
    m8b_31bbba_odBoxOk 6
      ⟨1861, 1893, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_109 :
    m8b_31bbba_odBoxOk 6
      ⟨1893, 1925, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_110 :
    m8b_31bbba_odBoxOk 6
      ⟨1925, 1957, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_111 :
    m8b_31bbba_odBoxOk 6
      ⟨1957, 1989, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_112 :
    m8b_31bbba_odBoxOk 6
      ⟨1989, 2021, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_113 :
    m8b_31bbba_odBoxOk 6
      ⟨2021, 2053, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_114 :
    m8b_31bbba_odBoxOk 6
      ⟨2053, 2085, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_115 :
    m8b_31bbba_odBoxOk 6
      ⟨2085, 2117, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_116 :
    m8b_31bbba_odBoxOk 6
      ⟨2117, 2149, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_117 :
    m8b_31bbba_odBoxOk 6
      ⟨2149, 2181, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_118 :
    m8b_31bbba_odBoxOk 6
      ⟨2181, 2213, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_119 :
    m8b_31bbba_odBoxOk 6
      ⟨2213, 2245, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_120 :
    m8b_31bbba_odBoxOk 6
      ⟨2245, 2277, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_121 :
    m8b_31bbba_odBoxOk 6
      ⟨2277, 2309, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_122 :
    m8b_31bbba_odBoxOk 6
      ⟨2309, 2373, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_123 :
    m8b_31bbba_odBoxOk 6
      ⟨2373, 2437, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_124 :
    m8b_31bbba_odBoxOk 6
      ⟨2437, 2501, 128, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_125 :
    m8b_31bbba_odBoxOk 6
      ⟨2501, 2565, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_126 :
    m8b_31bbba_odBoxOk 6
      ⟨2565, 2629, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_127 :
    m8b_31bbba_odBoxOk 6
      ⟨2629, 2693, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_128 :
    m8b_31bbba_odBoxOk 6
      ⟨2693, 2757, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_129 :
    m8b_31bbba_odBoxOk 6
      ⟨2757, 2821, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_130 :
    m8b_31bbba_odBoxOk 6
      ⟨2821, 2885, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_131 :
    m8b_31bbba_odBoxOk 6
      ⟨2885, 2949, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_132 :
    m8b_31bbba_odBoxOk 6
      ⟨2949, 3013, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_133 :
    m8b_31bbba_odBoxOk 6
      ⟨3013, 3077, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_134 :
    m8b_31bbba_odBoxOk 6
      ⟨3077, 3141, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_135 :
    m8b_31bbba_odBoxOk 6
      ⟨3141, 3205, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_136 :
    m8b_31bbba_odBoxOk 6
      ⟨3205, 3269, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_137 :
    m8b_31bbba_odBoxOk 6
      ⟨3269, 3397, 128, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_138 :
    m8b_31bbba_odBoxOk 6
      ⟨3397, 3525, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_139 :
    m8b_31bbba_odBoxOk 6
      ⟨3525, 3653, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_140 :
    m8b_31bbba_odBoxOk 6
      ⟨3653, 3781, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_141 :
    m8b_31bbba_odBoxOk 6
      ⟨3781, 3909, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_142 :
    m8b_31bbba_odBoxOk 6
      ⟨3909, 4037, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_143 :
    m8b_31bbba_odBoxOk 6
      ⟨4037, 4165, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_144 :
    m8b_31bbba_odBoxOk 6
      ⟨4165, 4293, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_145 :
    m8b_31bbba_odBoxOk 6
      ⟨4293, 4421, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_146 :
    m8b_31bbba_odBoxOk 6
      ⟨4421, 4549, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_147 :
    m8b_31bbba_odBoxOk 6
      ⟨4549, 4677, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_148 :
    m8b_31bbba_odBoxOk 6
      ⟨4677, 4805, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_149 :
    m8b_31bbba_odBoxOk 6
      ⟨4805, 4933, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_150 :
    m8b_31bbba_odBoxOk 6
      ⟨4933, 5061, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_151 :
    m8b_31bbba_odBoxOk 6
      ⟨5061, 5317, 128, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_152 :
    m8b_31bbba_odBoxOk 6
      ⟨5317, 5573, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_153 :
    m8b_31bbba_odBoxOk 6
      ⟨5573, 5829, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_154 :
    m8b_31bbba_odBoxOk 6
      ⟨11658, 11973, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_155 :
    m8b_31bbba_odBoxOk 6
      ⟨11973, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 6
      48 1
      1125 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 6
      48 1
      7 1 (m8b_31bbba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_59 <|
  hr
private theorem m8b_31bbba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 6
      48 1
      2245 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 6
      48 1
      1125 128 (m8b_31bbba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_119 <|
  hr
private theorem m8b_31bbba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 6
      48 1
      2245 128 m8b_31bbba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbba_od6_155 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_31bbba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbba_pPos m8b_31bbba_pNeg m8b_31bbba_pPosCol m8b_31bbba_pNegCol
      4132 4136 10870 10875 8000 6
      48 1
      7 1 m8b_31bbba_od6_boxes = true :=
  m8b_31bbba_od6_ok_s0 <|
  m8b_31bbba_od6_ok_s1 <|
  m8b_31bbba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
