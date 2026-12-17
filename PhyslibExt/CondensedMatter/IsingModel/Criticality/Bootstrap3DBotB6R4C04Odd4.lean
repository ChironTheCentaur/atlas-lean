/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4C04Core

/-!
# Mixed Odd Chunk 4 for `[0.51735,0.5177]x[1.3988,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6r4c_04` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4c_04_od4_0 :
    b6r4c_04_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_1 :
    b6r4c_04_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_2 :
    b6r4c_04_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_3 :
    b6r4c_04_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_4 :
    b6r4c_04_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_5 :
    b6r4c_04_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_6 :
    b6r4c_04_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_7 :
    b6r4c_04_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_8 :
    b6r4c_04_odBoxOk 4
      ⟨88, 89, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_9 :
    b6r4c_04_odBoxOk 4
      ⟨89, 90, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_10 :
    b6r4c_04_odBoxOk 4
      ⟨90, 91, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_11 :
    b6r4c_04_odBoxOk 4
      ⟨91, 92, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_12 :
    b6r4c_04_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_13 :
    b6r4c_04_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_14 :
    b6r4c_04_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_15 :
    b6r4c_04_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_16 :
    b6r4c_04_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_17 :
    b6r4c_04_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_18 :
    b6r4c_04_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_19 :
    b6r4c_04_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_20 :
    b6r4c_04_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_21 :
    b6r4c_04_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_22 :
    b6r4c_04_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_23 :
    b6r4c_04_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_24 :
    b6r4c_04_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_25 :
    b6r4c_04_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_26 :
    b6r4c_04_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_27 :
    b6r4c_04_odBoxOk 4
      ⟨780, 781, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_28 :
    b6r4c_04_odBoxOk 4
      ⟨781, 782, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_29 :
    b6r4c_04_odBoxOk 4
      ⟨1564, 1565, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_30 :
    b6r4c_04_odBoxOk 4
      ⟨1565, 1566, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_31 :
    b6r4c_04_odBoxOk 4
      ⟨1566, 1567, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_32 :
    b6r4c_04_odBoxOk 4
      ⟨1567, 1568, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_33 :
    b6r4c_04_odBoxOk 4
      ⟨1568, 1569, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_34 :
    b6r4c_04_odBoxOk 4
      ⟨1569, 1570, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_35 :
    b6r4c_04_odBoxOk 4
      ⟨785, 786, 128, 42, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_36 :
    b6r4c_04_odBoxOk 4
      ⟨786, 787, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_37 :
    b6r4c_04_odBoxOk 4
      ⟨787, 788, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_38 :
    b6r4c_04_odBoxOk 4
      ⟨788, 789, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_39 :
    b6r4c_04_odBoxOk 4
      ⟨789, 791, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_40 :
    b6r4c_04_odBoxOk 4
      ⟨791, 793, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_41 :
    b6r4c_04_odBoxOk 4
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_42 :
    b6r4c_04_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_43 :
    b6r4c_04_odBoxOk 4
      ⟨797, 801, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_44 :
    b6r4c_04_odBoxOk 4
      ⟨801, 805, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_45 :
    b6r4c_04_odBoxOk 4
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_46 :
    b6r4c_04_odBoxOk 4
      ⟨809, 813, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_47 :
    b6r4c_04_odBoxOk 4
      ⟨813, 817, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_48 :
    b6r4c_04_odBoxOk 4
      ⟨817, 821, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_49 :
    b6r4c_04_odBoxOk 4
      ⟨821, 829, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_50 :
    b6r4c_04_odBoxOk 4
      ⟨829, 837, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_51 :
    b6r4c_04_odBoxOk 4
      ⟨837, 845, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_52 :
    b6r4c_04_odBoxOk 4
      ⟨845, 853, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_53 :
    b6r4c_04_odBoxOk 4
      ⟨853, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_54 :
    b6r4c_04_odBoxOk 4
      ⟨861, 869, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_55 :
    b6r4c_04_odBoxOk 4
      ⟨869, 877, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_56 :
    b6r4c_04_odBoxOk 4
      ⟨877, 885, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_57 :
    b6r4c_04_odBoxOk 4
      ⟨885, 893, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_58 :
    b6r4c_04_odBoxOk 4
      ⟨893, 901, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_59 :
    b6r4c_04_odBoxOk 4
      ⟨901, 909, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_60 :
    b6r4c_04_odBoxOk 4
      ⟨909, 925, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_61 :
    b6r4c_04_odBoxOk 4
      ⟨925, 941, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_62 :
    b6r4c_04_odBoxOk 4
      ⟨941, 957, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_63 :
    b6r4c_04_odBoxOk 4
      ⟨957, 973, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_64 :
    b6r4c_04_odBoxOk 4
      ⟨973, 989, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_65 :
    b6r4c_04_odBoxOk 4
      ⟨989, 1005, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_66 :
    b6r4c_04_odBoxOk 4
      ⟨1005, 1021, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_67 :
    b6r4c_04_odBoxOk 4
      ⟨1021, 1037, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_68 :
    b6r4c_04_odBoxOk 4
      ⟨1037, 1053, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_69 :
    b6r4c_04_odBoxOk 4
      ⟨1053, 1069, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_70 :
    b6r4c_04_odBoxOk 4
      ⟨1069, 1085, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_71 :
    b6r4c_04_odBoxOk 4
      ⟨1085, 1101, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_72 :
    b6r4c_04_odBoxOk 4
      ⟨1101, 1117, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_73 :
    b6r4c_04_odBoxOk 4
      ⟨1117, 1133, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_74 :
    b6r4c_04_odBoxOk 4
      ⟨1133, 1149, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_75 :
    b6r4c_04_odBoxOk 4
      ⟨1149, 1165, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_76 :
    b6r4c_04_odBoxOk 4
      ⟨1165, 1181, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_77 :
    b6r4c_04_odBoxOk 4
      ⟨1181, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_78 :
    b6r4c_04_odBoxOk 4
      ⟨1189, 1197, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_79 :
    b6r4c_04_odBoxOk 4
      ⟨1197, 1205, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_80 :
    b6r4c_04_odBoxOk 4
      ⟨1205, 1213, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_81 :
    b6r4c_04_odBoxOk 4
      ⟨1213, 1221, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_82 :
    b6r4c_04_odBoxOk 4
      ⟨1221, 1229, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_83 :
    b6r4c_04_odBoxOk 4
      ⟨1229, 1237, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_84 :
    b6r4c_04_odBoxOk 4
      ⟨1237, 1245, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_85 :
    b6r4c_04_odBoxOk 4
      ⟨1245, 1253, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_86 :
    b6r4c_04_odBoxOk 4
      ⟨1253, 1261, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_87 :
    b6r4c_04_odBoxOk 4
      ⟨1261, 1269, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_88 :
    b6r4c_04_odBoxOk 4
      ⟨1269, 1277, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_89 :
    b6r4c_04_odBoxOk 4
      ⟨1277, 1285, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_90 :
    b6r4c_04_odBoxOk 4
      ⟨1285, 1289, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_91 :
    b6r4c_04_odBoxOk 4
      ⟨1289, 1293, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_92 :
    b6r4c_04_odBoxOk 4
      ⟨1293, 1297, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_93 :
    b6r4c_04_odBoxOk 4
      ⟨1297, 1301, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_94 :
    b6r4c_04_odBoxOk 4
      ⟨1301, 1305, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_95 :
    b6r4c_04_odBoxOk 4
      ⟨1305, 1309, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_96 :
    b6r4c_04_odBoxOk 4
      ⟨1309, 1313, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_97 :
    b6r4c_04_odBoxOk 4
      ⟨1313, 1317, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_98 :
    b6r4c_04_odBoxOk 4
      ⟨1317, 1321, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_99 :
    b6r4c_04_odBoxOk 4
      ⟨1321, 1323, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_100 :
    b6r4c_04_odBoxOk 4
      ⟨1323, 1325, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_101 :
    b6r4c_04_odBoxOk 4
      ⟨1325, 1327, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_102 :
    b6r4c_04_odBoxOk 4
      ⟨1327, 1329, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_103 :
    b6r4c_04_odBoxOk 4
      ⟨1329, 1331, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_104 :
    b6r4c_04_odBoxOk 4
      ⟨1331, 1333, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_105 :
    b6r4c_04_odBoxOk 4
      ⟨1333, 1335, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_106 :
    b6r4c_04_odBoxOk 4
      ⟨1335, 1337, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_107 :
    b6r4c_04_odBoxOk 4
      ⟨1337, 1339, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_108 :
    b6r4c_04_odBoxOk 4
      ⟨1339, 1341, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_109 :
    b6r4c_04_odBoxOk 4
      ⟨1341, 1343, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_110 :
    b6r4c_04_odBoxOk 4
      ⟨1343, 1345, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_111 :
    b6r4c_04_odBoxOk 4
      ⟨1345, 1347, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_112 :
    b6r4c_04_odBoxOk 4
      ⟨1347, 1349, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_113 :
    b6r4c_04_odBoxOk 4
      ⟨1349, 1353, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_114 :
    b6r4c_04_odBoxOk 4
      ⟨1353, 1357, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_115 :
    b6r4c_04_odBoxOk 4
      ⟨1357, 1361, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_116 :
    b6r4c_04_odBoxOk 4
      ⟨1361, 1365, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_117 :
    b6r4c_04_odBoxOk 4
      ⟨1365, 1369, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_118 :
    b6r4c_04_odBoxOk 4
      ⟨1369, 1373, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_119 :
    b6r4c_04_odBoxOk 4
      ⟨1373, 1377, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_120 :
    b6r4c_04_odBoxOk 4
      ⟨1377, 1381, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_121 :
    b6r4c_04_odBoxOk 4
      ⟨1381, 1389, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_122 :
    b6r4c_04_odBoxOk 4
      ⟨1389, 1397, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_123 :
    b6r4c_04_odBoxOk 4
      ⟨1397, 1405, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_124 :
    b6r4c_04_odBoxOk 4
      ⟨1405, 1413, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_125 :
    b6r4c_04_odBoxOk 4
      ⟨1413, 1421, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_126 :
    b6r4c_04_odBoxOk 4
      ⟨1421, 1429, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_127 :
    b6r4c_04_odBoxOk 4
      ⟨1429, 1437, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_128 :
    b6r4c_04_odBoxOk 4
      ⟨1437, 1445, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_129 :
    b6r4c_04_odBoxOk 4
      ⟨1445, 1453, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_130 :
    b6r4c_04_odBoxOk 4
      ⟨1453, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_131 :
    b6r4c_04_odBoxOk 4
      ⟨1461, 1477, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_132 :
    b6r4c_04_odBoxOk 4
      ⟨1477, 1493, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_133 :
    b6r4c_04_odBoxOk 4
      ⟨1493, 1509, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_134 :
    b6r4c_04_odBoxOk 4
      ⟨1509, 1525, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_135 :
    b6r4c_04_odBoxOk 4
      ⟨1525, 1541, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_136 :
    b6r4c_04_odBoxOk 4
      ⟨1541, 1557, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_137 :
    b6r4c_04_odBoxOk 4
      ⟨1557, 1573, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_138 :
    b6r4c_04_odBoxOk 4
      ⟨1573, 1589, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_139 :
    b6r4c_04_odBoxOk 4
      ⟨1589, 1605, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_140 :
    b6r4c_04_odBoxOk 4
      ⟨1605, 1621, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_141 :
    b6r4c_04_odBoxOk 4
      ⟨1621, 1637, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_142 :
    b6r4c_04_odBoxOk 4
      ⟨1637, 1653, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_143 :
    b6r4c_04_odBoxOk 4
      ⟨1653, 1685, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_144 :
    b6r4c_04_odBoxOk 4
      ⟨1685, 1717, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_145 :
    b6r4c_04_odBoxOk 4
      ⟨1717, 1749, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_146 :
    b6r4c_04_odBoxOk 4
      ⟨1749, 1781, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_147 :
    b6r4c_04_odBoxOk 4
      ⟨1781, 1813, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_148 :
    b6r4c_04_odBoxOk 4
      ⟨1813, 1845, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_149 :
    b6r4c_04_odBoxOk 4
      ⟨1845, 1877, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_150 :
    b6r4c_04_odBoxOk 4
      ⟨1877, 1909, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_151 :
    b6r4c_04_odBoxOk 4
      ⟨1909, 1941, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_152 :
    b6r4c_04_odBoxOk 4
      ⟨1941, 1973, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_153 :
    b6r4c_04_odBoxOk 4
      ⟨1973, 2005, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_154 :
    b6r4c_04_odBoxOk 4
      ⟨2005, 2037, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_155 :
    b6r4c_04_odBoxOk 4
      ⟨2037, 2069, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_156 :
    b6r4c_04_odBoxOk 4
      ⟨2069, 2101, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_157 :
    b6r4c_04_odBoxOk 4
      ⟨2101, 2165, 128, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_158 :
    b6r4c_04_odBoxOk 4
      ⟨2165, 2229, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_159 :
    b6r4c_04_odBoxOk 4
      ⟨2229, 2293, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_160 :
    b6r4c_04_odBoxOk 4
      ⟨2293, 2357, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_161 :
    b6r4c_04_odBoxOk 4
      ⟨2357, 2421, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_162 :
    b6r4c_04_odBoxOk 4
      ⟨2421, 2485, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_163 :
    b6r4c_04_odBoxOk 4
      ⟨2485, 2549, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_164 :
    b6r4c_04_odBoxOk 4
      ⟨2549, 2613, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_165 :
    b6r4c_04_odBoxOk 4
      ⟨2613, 2677, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_166 :
    b6r4c_04_odBoxOk 4
      ⟨2677, 2741, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_167 :
    b6r4c_04_odBoxOk 4
      ⟨2741, 2805, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_168 :
    b6r4c_04_odBoxOk 4
      ⟨2805, 2869, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_169 :
    b6r4c_04_odBoxOk 4
      ⟨2869, 2933, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_170 :
    b6r4c_04_odBoxOk 4
      ⟨2933, 2997, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_171 :
    b6r4c_04_odBoxOk 4
      ⟨2997, 3061, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_172 :
    b6r4c_04_odBoxOk 4
      ⟨3061, 3125, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_173 :
    b6r4c_04_odBoxOk 4
      ⟨3125, 3189, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_174 :
    b6r4c_04_odBoxOk 4
      ⟨3189, 3317, 128, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_175 :
    b6r4c_04_odBoxOk 4
      ⟨3317, 3445, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_176 :
    b6r4c_04_odBoxOk 4
      ⟨3445, 3573, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_177 :
    b6r4c_04_odBoxOk 4
      ⟨3573, 3701, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_178 :
    b6r4c_04_odBoxOk 4
      ⟨3701, 3829, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_179 :
    b6r4c_04_odBoxOk 4
      ⟨3829, 3957, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_180 :
    b6r4c_04_odBoxOk 4
      ⟨3957, 4085, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_181 :
    b6r4c_04_odBoxOk 4
      ⟨4085, 4213, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_182 :
    b6r4c_04_odBoxOk 4
      ⟨4213, 4341, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_183 :
    b6r4c_04_odBoxOk 4
      ⟨4341, 4469, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_184 :
    b6r4c_04_odBoxOk 4
      ⟨4469, 4597, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_185 :
    b6r4c_04_odBoxOk 4
      ⟨4597, 4725, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_186 :
    b6r4c_04_odBoxOk 4
      ⟨4725, 4853, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_187 :
    b6r4c_04_odBoxOk 4
      ⟨4853, 4981, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_188 :
    b6r4c_04_odBoxOk 4
      ⟨4981, 5109, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_189 :
    b6r4c_04_odBoxOk 4
      ⟨5109, 5237, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_190 :
    b6r4c_04_odBoxOk 4
      ⟨5237, 5365, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_191 :
    b6r4c_04_odBoxOk 4
      ⟨5365, 5621, 128, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_192 :
    b6r4c_04_odBoxOk 4
      ⟨5621, 5877, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_193 :
    b6r4c_04_odBoxOk 4
      ⟨5877, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4c_04_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 4
      48 1
      909 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 4
      48 1
      5 1 (b6r4c_04_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_59 <|
  hr
private theorem b6r4c_04_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 4
      48 1
      1377 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 4
      48 1
      909 128 (b6r4c_04_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_119 <|
  hr
private theorem b6r4c_04_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 4
      48 1
      3957 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 4
      48 1
      1377 128 (b6r4c_04_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_179 <|
  hr
private theorem b6r4c_04_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 4
      48 1
      3957 128 b6r4c_04_od4_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4c_04_od4_193 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4c_04_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4c_04_pPos b6r4c_04_pNeg b6r4c_04_pPosCol b6r4c_04_pNegCol
      10347 10354 27976 27980 20000 4
      48 1
      5 1 b6r4c_04_od4_boxes = true :=
  b6r4c_04_od4_ok_s0 <|
  b6r4c_04_od4_ok_s1 <|
  b6r4c_04_od4_ok_s2 <|
  b6r4c_04_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
