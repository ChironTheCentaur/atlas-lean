/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1104bbabaCore

/-!
# Mixed Odd Chunk 6 for `[0.516875,0.517]x[1.404,1.404125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t11_04bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t11_04bbaba_od6_0 :
    m9t11_04bbaba_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_1 :
    m9t11_04bbaba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_2 :
    m9t11_04bbaba_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_3 :
    m9t11_04bbaba_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_4 :
    m9t11_04bbaba_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_5 :
    m9t11_04bbaba_odBoxOk 6
      ⟨117, 118, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_6 :
    m9t11_04bbaba_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_7 :
    m9t11_04bbaba_odBoxOk 6
      ⟨237, 238, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_8 :
    m9t11_04bbaba_odBoxOk 6
      ⟨238, 239, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_9 :
    m9t11_04bbaba_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_10 :
    m9t11_04bbaba_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_11 :
    m9t11_04bbaba_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_12 :
    m9t11_04bbaba_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_13 :
    m9t11_04bbaba_odBoxOk 6
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_14 :
    m9t11_04bbaba_odBoxOk 6
      ⟨244, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_15 :
    m9t11_04bbaba_odBoxOk 6
      ⟨245, 246, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_16 :
    m9t11_04bbaba_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_17 :
    m9t11_04bbaba_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_18 :
    m9t11_04bbaba_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_19 :
    m9t11_04bbaba_odBoxOk 6
      ⟨249, 250, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_20 :
    m9t11_04bbaba_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_21 :
    m9t11_04bbaba_odBoxOk 6
      ⟨251, 252, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_22 :
    m9t11_04bbaba_odBoxOk 6
      ⟨504, 505, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_23 :
    m9t11_04bbaba_odBoxOk 6
      ⟨505, 506, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_24 :
    m9t11_04bbaba_odBoxOk 6
      ⟨506, 507, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_25 :
    m9t11_04bbaba_odBoxOk 6
      ⟨507, 508, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_26 :
    m9t11_04bbaba_odBoxOk 6
      ⟨508, 509, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_27 :
    m9t11_04bbaba_odBoxOk 6
      ⟨509, 510, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_28 :
    m9t11_04bbaba_odBoxOk 6
      ⟨510, 511, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_29 :
    m9t11_04bbaba_odBoxOk 6
      ⟨511, 512, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_30 :
    m9t11_04bbaba_odBoxOk 6
      ⟨512, 513, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_31 :
    m9t11_04bbaba_odBoxOk 6
      ⟨513, 514, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_32 :
    m9t11_04bbaba_odBoxOk 6
      ⟨514, 515, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_33 :
    m9t11_04bbaba_odBoxOk 6
      ⟨515, 516, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_34 :
    m9t11_04bbaba_odBoxOk 6
      ⟨516, 517, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_35 :
    m9t11_04bbaba_odBoxOk 6
      ⟨517, 518, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_36 :
    m9t11_04bbaba_odBoxOk 6
      ⟨518, 519, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_37 :
    m9t11_04bbaba_odBoxOk 6
      ⟨519, 520, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_38 :
    m9t11_04bbaba_odBoxOk 6
      ⟨520, 521, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_39 :
    m9t11_04bbaba_odBoxOk 6
      ⟨521, 522, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_40 :
    m9t11_04bbaba_odBoxOk 6
      ⟨522, 523, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_41 :
    m9t11_04bbaba_odBoxOk 6
      ⟨523, 524, 64, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_42 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1048, 1049, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_43 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1049, 1050, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_44 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1050, 1051, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_45 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1051, 1052, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_46 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1052, 1053, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_47 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1053, 1054, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_48 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1054, 1055, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_49 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1055, 1056, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_50 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1056, 1057, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_51 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1057, 1058, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_52 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1058, 1059, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_53 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1059, 1061, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_54 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1061, 1063, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_55 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1063, 1065, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_56 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1065, 1067, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_57 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1067, 1069, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_58 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1069, 1071, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_59 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1071, 1073, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_60 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1073, 1075, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_61 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1075, 1077, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_62 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1077, 1079, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_63 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1079, 1081, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_64 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1081, 1083, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_65 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1083, 1087, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_66 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1087, 1091, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_67 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1091, 1095, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_68 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1095, 1099, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_69 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1099, 1103, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_70 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1103, 1107, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_71 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1107, 1111, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_72 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1111, 1115, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_73 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1115, 1119, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_74 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1119, 1123, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_75 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1123, 1127, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_76 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1127, 1135, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_77 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1135, 1143, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_78 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1143, 1151, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_79 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1151, 1159, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_80 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1159, 1167, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_81 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1167, 1175, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_82 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1175, 1183, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_83 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1183, 1191, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_84 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1191, 1199, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_85 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1199, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_86 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1207, 1215, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_87 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1215, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_88 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1223, 1239, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_89 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1239, 1255, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_90 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1255, 1271, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_91 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1271, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_92 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1287, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_93 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1303, 1319, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_94 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1319, 1335, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_95 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1335, 1351, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_96 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1351, 1367, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_97 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1367, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_98 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1383, 1399, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_99 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1399, 1415, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_100 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1415, 1447, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_101 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1447, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_102 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1479, 1511, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_103 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1511, 1543, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_104 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1543, 1575, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_105 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1575, 1607, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_106 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1607, 1639, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_107 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1639, 1671, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_108 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1671, 1703, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_109 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1703, 1735, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_110 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1735, 1767, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_111 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1767, 1831, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_112 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1831, 1895, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_113 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1895, 1959, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_114 :
    m9t11_04bbaba_odBoxOk 6
      ⟨1959, 2023, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_115 :
    m9t11_04bbaba_odBoxOk 6
      ⟨2023, 2087, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_116 :
    m9t11_04bbaba_odBoxOk 6
      ⟨2087, 2151, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_117 :
    m9t11_04bbaba_odBoxOk 6
      ⟨2151, 2215, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_118 :
    m9t11_04bbaba_odBoxOk 6
      ⟨2215, 2279, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_119 :
    m9t11_04bbaba_odBoxOk 6
      ⟨2279, 2343, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_120 :
    m9t11_04bbaba_odBoxOk 6
      ⟨2343, 2407, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_121 :
    m9t11_04bbaba_odBoxOk 6
      ⟨2407, 2471, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_122 :
    m9t11_04bbaba_odBoxOk 6
      ⟨2471, 2599, 128, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_123 :
    m9t11_04bbaba_odBoxOk 6
      ⟨2599, 2727, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_124 :
    m9t11_04bbaba_odBoxOk 6
      ⟨2727, 2855, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_125 :
    m9t11_04bbaba_odBoxOk 6
      ⟨2855, 2983, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_126 :
    m9t11_04bbaba_odBoxOk 6
      ⟨2983, 3111, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_127 :
    m9t11_04bbaba_odBoxOk 6
      ⟨3111, 3239, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_128 :
    m9t11_04bbaba_odBoxOk 6
      ⟨3239, 3367, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_129 :
    m9t11_04bbaba_odBoxOk 6
      ⟨3367, 3495, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_130 :
    m9t11_04bbaba_odBoxOk 6
      ⟨3495, 3623, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_131 :
    m9t11_04bbaba_odBoxOk 6
      ⟨3623, 3751, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_132 :
    m9t11_04bbaba_odBoxOk 6
      ⟨3751, 4007, 128, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_133 :
    m9t11_04bbaba_odBoxOk 6
      ⟨4007, 4263, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_134 :
    m9t11_04bbaba_odBoxOk 6
      ⟨4263, 4519, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_135 :
    m9t11_04bbaba_odBoxOk 6
      ⟨4519, 4775, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_136 :
    m9t11_04bbaba_odBoxOk 6
      ⟨4775, 5031, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_137 :
    m9t11_04bbaba_odBoxOk 6
      ⟨5031, 5287, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_138 :
    m9t11_04bbaba_odBoxOk 6
      ⟨5287, 5543, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_139 :
    m9t11_04bbaba_odBoxOk 6
      ⟨5543, 5799, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_140 :
    m9t11_04bbaba_odBoxOk 6
      ⟨5799, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t11_04bbaba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbaba_pPos m9t11_04bbaba_pNeg m9t11_04bbaba_pPosCol m9t11_04bbaba_pNegCol
      4135 4136 11232 11233 8000 6
      48 1
      1073 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbaba_pPos m9t11_04bbaba_pNeg m9t11_04bbaba_pPosCol m9t11_04bbaba_pNegCol
      4135 4136 11232 11233 8000 6
      48 1
      7 1 (m9t11_04bbaba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_59 <|
  hr
private theorem m9t11_04bbaba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbaba_pPos m9t11_04bbaba_pNeg m9t11_04bbaba_pPosCol m9t11_04bbaba_pNegCol
      4135 4136 11232 11233 8000 6
      48 1
      2343 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbaba_pPos m9t11_04bbaba_pNeg m9t11_04bbaba_pPosCol m9t11_04bbaba_pNegCol
      4135 4136 11232 11233 8000 6
      48 1
      1073 128 (m9t11_04bbaba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_119 <|
  hr
private theorem m9t11_04bbaba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbaba_pPos m9t11_04bbaba_pNeg m9t11_04bbaba_pPosCol m9t11_04bbaba_pNegCol
      4135 4136 11232 11233 8000 6
      48 1
      2343 128 m9t11_04bbaba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t11_04bbaba_od6_140 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t11_04bbaba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t11_04bbaba_pPos m9t11_04bbaba_pNeg m9t11_04bbaba_pPosCol m9t11_04bbaba_pNegCol
      4135 4136 11232 11233 8000 6
      48 1
      7 1 m9t11_04bbaba_od6_boxes = true :=
  m9t11_04bbaba_od6_ok_s0 <|
  m9t11_04bbaba_od6_ok_s1 <|
  m9t11_04bbaba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
