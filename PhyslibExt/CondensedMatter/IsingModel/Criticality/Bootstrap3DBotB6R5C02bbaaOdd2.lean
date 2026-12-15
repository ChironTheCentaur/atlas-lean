/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaCore

/-!
# Mixed Odd Chunk 2 for `[0.517613,0.517656]x[1.399,1.3991]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6r5c_02bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5c_02bbaa_od2_0 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨24, 25, 8, 45, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_1 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨25, 26, 8, 45, 11, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_2 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_3 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_4 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_5 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_6 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_7 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_8 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_9 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_10 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_11 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨117, 118, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_12 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨118, 119, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_13 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_14 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_15 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨121, 122, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_16 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨122, 123, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_17 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨123, 124, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_18 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨124, 125, 32, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_19 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨250, 251, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_20 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨251, 252, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_21 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_22 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_23 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_24 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_25 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_26 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨257, 258, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_27 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨258, 259, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_28 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨518, 519, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_29 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨519, 520, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_30 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨520, 521, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_31 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨521, 522, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_32 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨522, 523, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_33 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨523, 524, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_34 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨524, 525, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_35 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨525, 526, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_36 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨526, 527, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_37 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1054, 1055, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_38 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1055, 1056, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_39 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1056, 1057, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_40 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1057, 1058, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_41 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1058, 1059, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_42 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1059, 1061, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_43 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1061, 1063, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_44 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1063, 1065, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_45 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1065, 1067, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_46 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1067, 1069, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_47 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1069, 1071, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_48 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1071, 1073, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_49 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1073, 1075, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_50 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1075, 1077, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_51 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1077, 1081, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_52 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1081, 1085, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_53 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1085, 1089, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_54 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1089, 1093, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_55 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1093, 1097, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_56 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1097, 1101, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_57 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1101, 1105, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_58 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1105, 1109, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_59 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1109, 1113, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_60 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1113, 1117, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_61 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1117, 1121, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_62 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1121, 1125, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_63 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1125, 1133, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_64 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1133, 1141, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_65 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1141, 1149, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_66 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1149, 1157, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_67 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1157, 1165, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_68 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1165, 1173, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_69 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1173, 1181, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_70 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1181, 1189, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_71 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1189, 1197, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_72 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1197, 1205, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_73 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1205, 1213, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_74 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1213, 1221, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_75 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1221, 1229, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_76 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1229, 1237, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_77 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1237, 1245, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_78 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1245, 1253, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_79 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1253, 1261, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_80 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1261, 1269, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_81 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1269, 1277, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_82 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1277, 1285, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_83 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1285, 1293, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_84 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1293, 1301, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_85 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1301, 1309, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_86 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1309, 1317, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_87 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1317, 1325, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_88 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1325, 1333, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_89 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1333, 1341, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_90 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1341, 1349, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_91 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1349, 1357, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_92 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1357, 1365, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_93 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1365, 1373, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_94 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1373, 1381, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_95 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1381, 1389, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_96 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1389, 1393, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_97 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1393, 1397, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_98 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1397, 1401, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_99 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1401, 1405, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_100 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1405, 1409, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_101 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1409, 1413, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_102 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1413, 1417, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_103 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1417, 1421, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_104 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1421, 1425, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_105 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1425, 1429, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_106 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1429, 1433, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_107 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1433, 1437, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_108 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1437, 1441, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_109 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1441, 1445, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_110 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1445, 1449, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_111 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1449, 1453, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_112 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1453, 1455, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_113 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1455, 1457, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_114 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1457, 1459, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_115 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1459, 1461, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_116 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1461, 1463, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_117 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1463, 1465, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_118 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1465, 1467, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_119 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1467, 1469, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_120 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1469, 1471, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_121 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1471, 1473, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_122 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1473, 1475, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_123 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1475, 1477, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_124 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1477, 1479, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_125 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1479, 1481, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_126 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1481, 1483, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_127 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1483, 1485, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_128 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1485, 1487, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_129 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1487, 1489, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_130 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1489, 1491, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_131 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1491, 1493, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_132 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1493, 1495, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_133 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1495, 1497, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_134 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1497, 1499, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_135 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1499, 1501, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_136 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1501, 1503, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_137 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1503, 1505, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_138 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1505, 1507, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_139 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1507, 1511, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_140 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1511, 1515, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_141 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1515, 1519, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_142 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1519, 1523, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_143 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1523, 1527, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_144 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1527, 1531, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_145 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1531, 1535, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_146 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1535, 1539, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_147 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1539, 1543, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_148 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1543, 1547, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_149 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1547, 1551, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_150 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1551, 1555, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_151 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1555, 1563, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_152 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1563, 1571, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_153 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1571, 1579, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_154 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1579, 1587, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_155 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1587, 1595, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_156 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1595, 1603, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_157 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1603, 1611, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_158 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1611, 1619, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_159 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1619, 1627, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_160 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1627, 1635, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_161 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1635, 1643, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_162 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1643, 1651, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_163 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1651, 1659, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_164 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1659, 1667, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_165 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1667, 1675, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_166 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1675, 1683, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_167 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1683, 1699, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_168 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1699, 1715, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_169 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1715, 1731, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_170 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1731, 1747, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_171 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1747, 1763, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_172 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1763, 1779, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_173 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1779, 1795, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_174 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1795, 1811, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_175 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1811, 1827, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_176 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1827, 1843, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_177 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1843, 1859, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_178 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1859, 1875, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_179 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1875, 1891, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_180 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1891, 1907, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_181 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1907, 1923, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_182 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1923, 1939, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_183 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1939, 1955, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_184 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1955, 1971, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_185 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1971, 1987, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_186 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨1987, 2003, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_187 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2003, 2019, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_188 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2019, 2051, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_189 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2051, 2083, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_190 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2083, 2115, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_191 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2115, 2147, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_192 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2147, 2179, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_193 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2179, 2211, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_194 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2211, 2243, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_195 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2243, 2275, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_196 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2275, 2307, 256, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_197 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2307, 2339, 256, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_198 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2339, 2371, 256, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_199 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2371, 2403, 256, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_200 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2403, 2435, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_201 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2435, 2467, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_202 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2467, 2499, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_203 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2499, 2531, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_204 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2531, 2563, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_205 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2563, 2595, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_206 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2595, 2627, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_207 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2627, 2659, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_208 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2659, 2691, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_209 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2691, 2723, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_210 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2723, 2755, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_211 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2755, 2819, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_212 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2819, 2883, 256, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_213 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2883, 2947, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_214 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨2947, 3011, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_215 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨3011, 3075, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_216 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨3075, 3139, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_217 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨3139, 3203, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_218 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨3203, 3267, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_219 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨3267, 3331, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_220 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨3331, 3395, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_221 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨3395, 3459, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_222 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨3459, 3523, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_223 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨3523, 3587, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_224 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨3587, 3651, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_225 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨3651, 3715, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_226 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨3715, 3779, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_227 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨3779, 3843, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_228 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨3843, 3907, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_229 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨3907, 3971, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_230 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨3971, 4099, 256, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_231 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4099, 4227, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_232 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4227, 4355, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_233 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4355, 4483, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_234 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4483, 4611, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_235 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4611, 4739, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_236 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4739, 4867, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_237 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4867, 4995, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_238 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨4995, 5123, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_239 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨5123, 5251, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_240 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨5251, 5379, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_241 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨5379, 5507, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_242 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨5507, 5635, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_243 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨5635, 5763, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_244 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨5763, 5891, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_245 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨5891, 6019, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_246 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨6019, 6147, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_247 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨6147, 6275, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_248 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨6275, 6531, 256, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_249 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨6531, 6787, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_250 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨6787, 7043, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_251 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨7043, 7299, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_252 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨7299, 7555, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_253 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨7555, 7811, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_254 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨7811, 8067, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_255 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨8067, 8323, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_256 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨8323, 8579, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_257 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨8579, 8835, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_258 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨8835, 9091, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_259 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨9091, 9347, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_260 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨9347, 9603, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_261 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨9603, 9859, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_262 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨9859, 10115, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_263 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨10115, 10371, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_264 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨10371, 10627, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_265 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨10627, 11139, 256, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_266 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨11139, 11651, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_267 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨23302, 23939, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_268 :
    b6r5c_02bbaa_odBoxOk 2
      ⟨23939, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 2
      48 1
      1113 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 2
      48 1
      3 1 (b6r5c_02bbaa_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_59 <|
  hr
private theorem b6r5c_02bbaa_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 2
      48 1
      1469 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 2
      48 1
      1113 256 (b6r5c_02bbaa_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_119 <|
  hr
private theorem b6r5c_02bbaa_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 2
      48 1
      1891 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 2
      48 1
      1469 256 (b6r5c_02bbaa_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_179 <|
  hr
private theorem b6r5c_02bbaa_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 2
      48 1
      5251 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 2
      48 1
      1891 256 (b6r5c_02bbaa_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_239 <|
  hr
private theorem b6r5c_02bbaa_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 2
      48 1
      5251 256 b6r5c_02bbaa_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od2_268 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r5c_02bbaa_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 2
      48 1
      3 1 b6r5c_02bbaa_od2_boxes = true :=
  b6r5c_02bbaa_od2_ok_s0 <|
  b6r5c_02bbaa_od2_ok_s1 <|
  b6r5c_02bbaa_od2_ok_s2 <|
  b6r5c_02bbaa_od2_ok_s3 <|
  b6r5c_02bbaa_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
