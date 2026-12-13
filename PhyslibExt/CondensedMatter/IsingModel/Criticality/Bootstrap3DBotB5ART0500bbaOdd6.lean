/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbaCore

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.5184]x[1.382792,1.383146]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b5art5_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00bba_od6_0 :
    b5art5_00bba_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_1 :
    b5art5_00bba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_2 :
    b5art5_00bba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_3 :
    b5art5_00bba_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_4 :
    b5art5_00bba_odBoxOk 6
      ⟨116, 117, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_5 :
    b5art5_00bba_odBoxOk 6
      ⟨234, 235, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_6 :
    b5art5_00bba_odBoxOk 6
      ⟨235, 236, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_7 :
    b5art5_00bba_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_8 :
    b5art5_00bba_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_9 :
    b5art5_00bba_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_10 :
    b5art5_00bba_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_11 :
    b5art5_00bba_odBoxOk 6
      ⟨480, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_12 :
    b5art5_00bba_odBoxOk 6
      ⟨481, 482, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_13 :
    b5art5_00bba_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_14 :
    b5art5_00bba_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_15 :
    b5art5_00bba_odBoxOk 6
      ⟨484, 485, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_16 :
    b5art5_00bba_odBoxOk 6
      ⟨485, 486, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_17 :
    b5art5_00bba_odBoxOk 6
      ⟨972, 973, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_18 :
    b5art5_00bba_odBoxOk 6
      ⟨973, 974, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_19 :
    b5art5_00bba_odBoxOk 6
      ⟨974, 975, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_20 :
    b5art5_00bba_odBoxOk 6
      ⟨975, 976, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_21 :
    b5art5_00bba_odBoxOk 6
      ⟨976, 977, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_22 :
    b5art5_00bba_odBoxOk 6
      ⟨977, 978, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_23 :
    b5art5_00bba_odBoxOk 6
      ⟨978, 979, 128, 41, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_24 :
    b5art5_00bba_odBoxOk 6
      ⟨979, 980, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_25 :
    b5art5_00bba_odBoxOk 6
      ⟨980, 981, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_26 :
    b5art5_00bba_odBoxOk 6
      ⟨981, 982, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_27 :
    b5art5_00bba_odBoxOk 6
      ⟨982, 983, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_28 :
    b5art5_00bba_odBoxOk 6
      ⟨983, 984, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_29 :
    b5art5_00bba_odBoxOk 6
      ⟨984, 985, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_30 :
    b5art5_00bba_odBoxOk 6
      ⟨985, 987, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_31 :
    b5art5_00bba_odBoxOk 6
      ⟨987, 989, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_32 :
    b5art5_00bba_odBoxOk 6
      ⟨989, 991, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_33 :
    b5art5_00bba_odBoxOk 6
      ⟨991, 993, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_34 :
    b5art5_00bba_odBoxOk 6
      ⟨993, 995, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_35 :
    b5art5_00bba_odBoxOk 6
      ⟨995, 997, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_36 :
    b5art5_00bba_odBoxOk 6
      ⟨997, 1001, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_37 :
    b5art5_00bba_odBoxOk 6
      ⟨1001, 1005, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_38 :
    b5art5_00bba_odBoxOk 6
      ⟨1005, 1009, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_39 :
    b5art5_00bba_odBoxOk 6
      ⟨1009, 1013, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_40 :
    b5art5_00bba_odBoxOk 6
      ⟨1013, 1017, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_41 :
    b5art5_00bba_odBoxOk 6
      ⟨1017, 1021, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_42 :
    b5art5_00bba_odBoxOk 6
      ⟨1021, 1025, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_43 :
    b5art5_00bba_odBoxOk 6
      ⟨1025, 1029, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_44 :
    b5art5_00bba_odBoxOk 6
      ⟨1029, 1033, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_45 :
    b5art5_00bba_odBoxOk 6
      ⟨1033, 1037, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_46 :
    b5art5_00bba_odBoxOk 6
      ⟨1037, 1045, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_47 :
    b5art5_00bba_odBoxOk 6
      ⟨1045, 1053, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_48 :
    b5art5_00bba_odBoxOk 6
      ⟨1053, 1061, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_49 :
    b5art5_00bba_odBoxOk 6
      ⟨1061, 1069, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_50 :
    b5art5_00bba_odBoxOk 6
      ⟨1069, 1077, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_51 :
    b5art5_00bba_odBoxOk 6
      ⟨1077, 1085, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_52 :
    b5art5_00bba_odBoxOk 6
      ⟨1085, 1093, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_53 :
    b5art5_00bba_odBoxOk 6
      ⟨1093, 1101, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_54 :
    b5art5_00bba_odBoxOk 6
      ⟨1101, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_55 :
    b5art5_00bba_odBoxOk 6
      ⟨1109, 1117, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_56 :
    b5art5_00bba_odBoxOk 6
      ⟨1117, 1125, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_57 :
    b5art5_00bba_odBoxOk 6
      ⟨1125, 1133, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_58 :
    b5art5_00bba_odBoxOk 6
      ⟨1133, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_59 :
    b5art5_00bba_odBoxOk 6
      ⟨1141, 1149, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_60 :
    b5art5_00bba_odBoxOk 6
      ⟨1149, 1157, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_61 :
    b5art5_00bba_odBoxOk 6
      ⟨1157, 1165, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_62 :
    b5art5_00bba_odBoxOk 6
      ⟨1165, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_63 :
    b5art5_00bba_odBoxOk 6
      ⟨1173, 1181, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_64 :
    b5art5_00bba_odBoxOk 6
      ⟨1181, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_65 :
    b5art5_00bba_odBoxOk 6
      ⟨1189, 1197, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_66 :
    b5art5_00bba_odBoxOk 6
      ⟨1197, 1205, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_67 :
    b5art5_00bba_odBoxOk 6
      ⟨1205, 1213, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_68 :
    b5art5_00bba_odBoxOk 6
      ⟨1213, 1221, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_69 :
    b5art5_00bba_odBoxOk 6
      ⟨1221, 1229, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_70 :
    b5art5_00bba_odBoxOk 6
      ⟨1229, 1237, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_71 :
    b5art5_00bba_odBoxOk 6
      ⟨1237, 1245, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_72 :
    b5art5_00bba_odBoxOk 6
      ⟨1245, 1253, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_73 :
    b5art5_00bba_odBoxOk 6
      ⟨1253, 1261, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_74 :
    b5art5_00bba_odBoxOk 6
      ⟨1261, 1269, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_75 :
    b5art5_00bba_odBoxOk 6
      ⟨1269, 1277, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_76 :
    b5art5_00bba_odBoxOk 6
      ⟨1277, 1285, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_77 :
    b5art5_00bba_odBoxOk 6
      ⟨1285, 1293, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_78 :
    b5art5_00bba_odBoxOk 6
      ⟨1293, 1301, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_79 :
    b5art5_00bba_odBoxOk 6
      ⟨1301, 1309, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_80 :
    b5art5_00bba_odBoxOk 6
      ⟨1309, 1317, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_81 :
    b5art5_00bba_odBoxOk 6
      ⟨1317, 1325, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_82 :
    b5art5_00bba_odBoxOk 6
      ⟨1325, 1333, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_83 :
    b5art5_00bba_odBoxOk 6
      ⟨1333, 1341, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_84 :
    b5art5_00bba_odBoxOk 6
      ⟨1341, 1349, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_85 :
    b5art5_00bba_odBoxOk 6
      ⟨1349, 1357, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_86 :
    b5art5_00bba_odBoxOk 6
      ⟨1357, 1365, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_87 :
    b5art5_00bba_odBoxOk 6
      ⟨1365, 1373, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_88 :
    b5art5_00bba_odBoxOk 6
      ⟨1373, 1381, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_89 :
    b5art5_00bba_odBoxOk 6
      ⟨1381, 1389, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_90 :
    b5art5_00bba_odBoxOk 6
      ⟨1389, 1397, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_91 :
    b5art5_00bba_odBoxOk 6
      ⟨1397, 1405, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_92 :
    b5art5_00bba_odBoxOk 6
      ⟨1405, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_93 :
    b5art5_00bba_odBoxOk 6
      ⟨1413, 1421, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_94 :
    b5art5_00bba_odBoxOk 6
      ⟨1421, 1429, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_95 :
    b5art5_00bba_odBoxOk 6
      ⟨1429, 1437, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_96 :
    b5art5_00bba_odBoxOk 6
      ⟨1437, 1445, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_97 :
    b5art5_00bba_odBoxOk 6
      ⟨1445, 1453, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_98 :
    b5art5_00bba_odBoxOk 6
      ⟨1453, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_99 :
    b5art5_00bba_odBoxOk 6
      ⟨1461, 1469, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_100 :
    b5art5_00bba_odBoxOk 6
      ⟨1469, 1477, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_101 :
    b5art5_00bba_odBoxOk 6
      ⟨1477, 1485, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_102 :
    b5art5_00bba_odBoxOk 6
      ⟨1485, 1493, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_103 :
    b5art5_00bba_odBoxOk 6
      ⟨1493, 1501, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_104 :
    b5art5_00bba_odBoxOk 6
      ⟨1501, 1509, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_105 :
    b5art5_00bba_odBoxOk 6
      ⟨1509, 1517, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_106 :
    b5art5_00bba_odBoxOk 6
      ⟨1517, 1525, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_107 :
    b5art5_00bba_odBoxOk 6
      ⟨1525, 1533, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_108 :
    b5art5_00bba_odBoxOk 6
      ⟨1533, 1541, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_109 :
    b5art5_00bba_odBoxOk 6
      ⟨1541, 1549, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_110 :
    b5art5_00bba_odBoxOk 6
      ⟨1549, 1557, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_111 :
    b5art5_00bba_odBoxOk 6
      ⟨1557, 1565, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_112 :
    b5art5_00bba_odBoxOk 6
      ⟨1565, 1573, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_113 :
    b5art5_00bba_odBoxOk 6
      ⟨1573, 1581, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_114 :
    b5art5_00bba_odBoxOk 6
      ⟨1581, 1589, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_115 :
    b5art5_00bba_odBoxOk 6
      ⟨1589, 1597, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_116 :
    b5art5_00bba_odBoxOk 6
      ⟨1597, 1605, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_117 :
    b5art5_00bba_odBoxOk 6
      ⟨1605, 1613, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_118 :
    b5art5_00bba_odBoxOk 6
      ⟨1613, 1621, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_119 :
    b5art5_00bba_odBoxOk 6
      ⟨1621, 1629, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_120 :
    b5art5_00bba_odBoxOk 6
      ⟨1629, 1645, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_121 :
    b5art5_00bba_odBoxOk 6
      ⟨1645, 1661, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_122 :
    b5art5_00bba_odBoxOk 6
      ⟨1661, 1677, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_123 :
    b5art5_00bba_odBoxOk 6
      ⟨1677, 1693, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_124 :
    b5art5_00bba_odBoxOk 6
      ⟨1693, 1709, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_125 :
    b5art5_00bba_odBoxOk 6
      ⟨1709, 1725, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_126 :
    b5art5_00bba_odBoxOk 6
      ⟨1725, 1741, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_127 :
    b5art5_00bba_odBoxOk 6
      ⟨1741, 1757, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_128 :
    b5art5_00bba_odBoxOk 6
      ⟨1757, 1773, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_129 :
    b5art5_00bba_odBoxOk 6
      ⟨1773, 1789, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_130 :
    b5art5_00bba_odBoxOk 6
      ⟨1789, 1805, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_131 :
    b5art5_00bba_odBoxOk 6
      ⟨1805, 1821, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_132 :
    b5art5_00bba_odBoxOk 6
      ⟨1821, 1837, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_133 :
    b5art5_00bba_odBoxOk 6
      ⟨1837, 1853, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_134 :
    b5art5_00bba_odBoxOk 6
      ⟨1853, 1869, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_135 :
    b5art5_00bba_odBoxOk 6
      ⟨1869, 1885, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_136 :
    b5art5_00bba_odBoxOk 6
      ⟨1885, 1917, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_137 :
    b5art5_00bba_odBoxOk 6
      ⟨1917, 1949, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_138 :
    b5art5_00bba_odBoxOk 6
      ⟨1949, 1981, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_139 :
    b5art5_00bba_odBoxOk 6
      ⟨1981, 2013, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_140 :
    b5art5_00bba_odBoxOk 6
      ⟨2013, 2045, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_141 :
    b5art5_00bba_odBoxOk 6
      ⟨2045, 2077, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_142 :
    b5art5_00bba_odBoxOk 6
      ⟨2077, 2109, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_143 :
    b5art5_00bba_odBoxOk 6
      ⟨2109, 2141, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_144 :
    b5art5_00bba_odBoxOk 6
      ⟨2141, 2173, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_145 :
    b5art5_00bba_odBoxOk 6
      ⟨2173, 2205, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_146 :
    b5art5_00bba_odBoxOk 6
      ⟨2205, 2237, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_147 :
    b5art5_00bba_odBoxOk 6
      ⟨2237, 2269, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_148 :
    b5art5_00bba_odBoxOk 6
      ⟨2269, 2301, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_149 :
    b5art5_00bba_odBoxOk 6
      ⟨2301, 2333, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_150 :
    b5art5_00bba_odBoxOk 6
      ⟨2333, 2365, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_151 :
    b5art5_00bba_odBoxOk 6
      ⟨2365, 2397, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_152 :
    b5art5_00bba_odBoxOk 6
      ⟨2397, 2461, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_153 :
    b5art5_00bba_odBoxOk 6
      ⟨2461, 2525, 128, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_154 :
    b5art5_00bba_odBoxOk 6
      ⟨2525, 2589, 128, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_155 :
    b5art5_00bba_odBoxOk 6
      ⟨2589, 2653, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_156 :
    b5art5_00bba_odBoxOk 6
      ⟨2653, 2717, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_157 :
    b5art5_00bba_odBoxOk 6
      ⟨2717, 2781, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_158 :
    b5art5_00bba_odBoxOk 6
      ⟨2781, 2845, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_159 :
    b5art5_00bba_odBoxOk 6
      ⟨2845, 2909, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_160 :
    b5art5_00bba_odBoxOk 6
      ⟨2909, 2973, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_161 :
    b5art5_00bba_odBoxOk 6
      ⟨2973, 3037, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_162 :
    b5art5_00bba_odBoxOk 6
      ⟨3037, 3101, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_163 :
    b5art5_00bba_odBoxOk 6
      ⟨3101, 3165, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_164 :
    b5art5_00bba_odBoxOk 6
      ⟨3165, 3229, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_165 :
    b5art5_00bba_odBoxOk 6
      ⟨3229, 3293, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_166 :
    b5art5_00bba_odBoxOk 6
      ⟨3293, 3357, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_167 :
    b5art5_00bba_odBoxOk 6
      ⟨3357, 3421, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_168 :
    b5art5_00bba_odBoxOk 6
      ⟨3421, 3549, 128, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_169 :
    b5art5_00bba_odBoxOk 6
      ⟨3549, 3677, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_170 :
    b5art5_00bba_odBoxOk 6
      ⟨3677, 3805, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_171 :
    b5art5_00bba_odBoxOk 6
      ⟨3805, 3933, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_172 :
    b5art5_00bba_odBoxOk 6
      ⟨3933, 4061, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_173 :
    b5art5_00bba_odBoxOk 6
      ⟨4061, 4189, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_174 :
    b5art5_00bba_odBoxOk 6
      ⟨4189, 4317, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_175 :
    b5art5_00bba_odBoxOk 6
      ⟨4317, 4445, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_176 :
    b5art5_00bba_odBoxOk 6
      ⟨4445, 4573, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_177 :
    b5art5_00bba_odBoxOk 6
      ⟨4573, 4701, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_178 :
    b5art5_00bba_odBoxOk 6
      ⟨4701, 4829, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_179 :
    b5art5_00bba_odBoxOk 6
      ⟨4829, 4957, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_180 :
    b5art5_00bba_odBoxOk 6
      ⟨4957, 5085, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_181 :
    b5art5_00bba_odBoxOk 6
      ⟨5085, 5213, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_182 :
    b5art5_00bba_odBoxOk 6
      ⟨5213, 5341, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_183 :
    b5art5_00bba_odBoxOk 6
      ⟨5341, 5469, 128, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_184 :
    b5art5_00bba_odBoxOk 6
      ⟨5469, 5725, 128, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_185 :
    b5art5_00bba_odBoxOk 6
      ⟨11450, 11869, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_186 :
    b5art5_00bba_odBoxOk 6
      ⟨11869, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 6
      48 1
      1149 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 6
      48 1
      7 1 (b5art5_00bba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_59 <|
  hr
private theorem b5art5_00bba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 6
      48 1
      1629 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 6
      48 1
      1149 128 (b5art5_00bba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_119 <|
  hr
private theorem b5art5_00bba_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 6
      48 1
      4957 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 6
      48 1
      1629 128 (b5art5_00bba_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_179 <|
  hr
private theorem b5art5_00bba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 6
      48 1
      4957 128 b5art5_00bba_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od6_186 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5art5_00bba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 6
      48 1
      7 1 b5art5_00bba_od6_boxes = true :=
  b5art5_00bba_od6_ok_s0 <|
  b5art5_00bba_od6_ok_s1 <|
  b5art5_00bba_od6_ok_s2 <|
  b5art5_00bba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
