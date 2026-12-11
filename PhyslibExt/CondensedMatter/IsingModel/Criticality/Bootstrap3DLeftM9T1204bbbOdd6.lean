/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204bbbCore

/-!
# Mixed Odd Chunk 6 for `[0.51675,0.517]x[1.40625,1.4065]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9t12_04bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_04bbb_od6_0 :
    m9t12_04bbb_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_1 :
    m9t12_04bbb_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_2 :
    m9t12_04bbb_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_3 :
    m9t12_04bbb_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_4 :
    m9t12_04bbb_odBoxOk 6
      ⟨116, 117, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_5 :
    m9t12_04bbb_odBoxOk 6
      ⟨117, 118, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_6 :
    m9t12_04bbb_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_7 :
    m9t12_04bbb_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_8 :
    m9t12_04bbb_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_9 :
    m9t12_04bbb_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_10 :
    m9t12_04bbb_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_11 :
    m9t12_04bbb_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_12 :
    m9t12_04bbb_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_13 :
    m9t12_04bbb_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_14 :
    m9t12_04bbb_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_15 :
    m9t12_04bbb_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_16 :
    m9t12_04bbb_odBoxOk 6
      ⟨248, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_17 :
    m9t12_04bbb_odBoxOk 6
      ⟨249, 250, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_18 :
    m9t12_04bbb_odBoxOk 6
      ⟨250, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_19 :
    m9t12_04bbb_odBoxOk 6
      ⟨251, 252, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_20 :
    m9t12_04bbb_odBoxOk 6
      ⟨252, 253, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_21 :
    m9t12_04bbb_odBoxOk 6
      ⟨253, 254, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_22 :
    m9t12_04bbb_odBoxOk 6
      ⟨254, 255, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_23 :
    m9t12_04bbb_odBoxOk 6
      ⟨255, 256, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_24 :
    m9t12_04bbb_odBoxOk 6
      ⟨256, 257, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_25 :
    m9t12_04bbb_odBoxOk 6
      ⟨514, 515, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_26 :
    m9t12_04bbb_odBoxOk 6
      ⟨515, 516, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_27 :
    m9t12_04bbb_odBoxOk 6
      ⟨516, 517, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_28 :
    m9t12_04bbb_odBoxOk 6
      ⟨517, 518, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_29 :
    m9t12_04bbb_odBoxOk 6
      ⟨518, 519, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_30 :
    m9t12_04bbb_odBoxOk 6
      ⟨519, 520, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_31 :
    m9t12_04bbb_odBoxOk 6
      ⟨520, 521, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_32 :
    m9t12_04bbb_odBoxOk 6
      ⟨521, 522, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_33 :
    m9t12_04bbb_odBoxOk 6
      ⟨522, 523, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_34 :
    m9t12_04bbb_odBoxOk 6
      ⟨1046, 1047, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_35 :
    m9t12_04bbb_odBoxOk 6
      ⟨1047, 1048, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_36 :
    m9t12_04bbb_odBoxOk 6
      ⟨1048, 1049, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_37 :
    m9t12_04bbb_odBoxOk 6
      ⟨1049, 1050, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_38 :
    m9t12_04bbb_odBoxOk 6
      ⟨1050, 1051, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_39 :
    m9t12_04bbb_odBoxOk 6
      ⟨1051, 1052, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_40 :
    m9t12_04bbb_odBoxOk 6
      ⟨1052, 1053, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_41 :
    m9t12_04bbb_odBoxOk 6
      ⟨1053, 1054, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_42 :
    m9t12_04bbb_odBoxOk 6
      ⟨1054, 1055, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_43 :
    m9t12_04bbb_odBoxOk 6
      ⟨1055, 1057, 128, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_44 :
    m9t12_04bbb_odBoxOk 6
      ⟨1057, 1059, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_45 :
    m9t12_04bbb_odBoxOk 6
      ⟨1059, 1061, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_46 :
    m9t12_04bbb_odBoxOk 6
      ⟨1061, 1063, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_47 :
    m9t12_04bbb_odBoxOk 6
      ⟨1063, 1065, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_48 :
    m9t12_04bbb_odBoxOk 6
      ⟨1065, 1067, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_49 :
    m9t12_04bbb_odBoxOk 6
      ⟨1067, 1069, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_50 :
    m9t12_04bbb_odBoxOk 6
      ⟨1069, 1073, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_51 :
    m9t12_04bbb_odBoxOk 6
      ⟨1073, 1077, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_52 :
    m9t12_04bbb_odBoxOk 6
      ⟨1077, 1081, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_53 :
    m9t12_04bbb_odBoxOk 6
      ⟨1081, 1085, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_54 :
    m9t12_04bbb_odBoxOk 6
      ⟨1085, 1089, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_55 :
    m9t12_04bbb_odBoxOk 6
      ⟨1089, 1093, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_56 :
    m9t12_04bbb_odBoxOk 6
      ⟨1093, 1097, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_57 :
    m9t12_04bbb_odBoxOk 6
      ⟨1097, 1101, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_58 :
    m9t12_04bbb_odBoxOk 6
      ⟨1101, 1109, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_59 :
    m9t12_04bbb_odBoxOk 6
      ⟨1109, 1117, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_60 :
    m9t12_04bbb_odBoxOk 6
      ⟨1117, 1125, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_61 :
    m9t12_04bbb_odBoxOk 6
      ⟨1125, 1133, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_62 :
    m9t12_04bbb_odBoxOk 6
      ⟨1133, 1141, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_63 :
    m9t12_04bbb_odBoxOk 6
      ⟨1141, 1149, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_64 :
    m9t12_04bbb_odBoxOk 6
      ⟨1149, 1157, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_65 :
    m9t12_04bbb_odBoxOk 6
      ⟨1157, 1165, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_66 :
    m9t12_04bbb_odBoxOk 6
      ⟨1165, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_67 :
    m9t12_04bbb_odBoxOk 6
      ⟨1173, 1189, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_68 :
    m9t12_04bbb_odBoxOk 6
      ⟨1189, 1205, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_69 :
    m9t12_04bbb_odBoxOk 6
      ⟨1205, 1221, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_70 :
    m9t12_04bbb_odBoxOk 6
      ⟨1221, 1237, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_71 :
    m9t12_04bbb_odBoxOk 6
      ⟨1237, 1253, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_72 :
    m9t12_04bbb_odBoxOk 6
      ⟨1253, 1269, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_73 :
    m9t12_04bbb_odBoxOk 6
      ⟨1269, 1285, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_74 :
    m9t12_04bbb_odBoxOk 6
      ⟨1285, 1301, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_75 :
    m9t12_04bbb_odBoxOk 6
      ⟨1301, 1317, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_76 :
    m9t12_04bbb_odBoxOk 6
      ⟨1317, 1333, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_77 :
    m9t12_04bbb_odBoxOk 6
      ⟨1333, 1365, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_78 :
    m9t12_04bbb_odBoxOk 6
      ⟨1365, 1397, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_79 :
    m9t12_04bbb_odBoxOk 6
      ⟨1397, 1429, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_80 :
    m9t12_04bbb_odBoxOk 6
      ⟨1429, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_81 :
    m9t12_04bbb_odBoxOk 6
      ⟨1461, 1493, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_82 :
    m9t12_04bbb_odBoxOk 6
      ⟨1493, 1525, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_83 :
    m9t12_04bbb_odBoxOk 6
      ⟨1525, 1557, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_84 :
    m9t12_04bbb_odBoxOk 6
      ⟨1557, 1589, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_85 :
    m9t12_04bbb_odBoxOk 6
      ⟨1589, 1621, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_86 :
    m9t12_04bbb_odBoxOk 6
      ⟨1621, 1653, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_87 :
    m9t12_04bbb_odBoxOk 6
      ⟨1653, 1717, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_88 :
    m9t12_04bbb_odBoxOk 6
      ⟨1717, 1781, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_89 :
    m9t12_04bbb_odBoxOk 6
      ⟨1781, 1845, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_90 :
    m9t12_04bbb_odBoxOk 6
      ⟨1845, 1909, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_91 :
    m9t12_04bbb_odBoxOk 6
      ⟨1909, 1973, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_92 :
    m9t12_04bbb_odBoxOk 6
      ⟨1973, 2037, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_93 :
    m9t12_04bbb_odBoxOk 6
      ⟨2037, 2101, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_94 :
    m9t12_04bbb_odBoxOk 6
      ⟨2101, 2165, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_95 :
    m9t12_04bbb_odBoxOk 6
      ⟨2165, 2229, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_96 :
    m9t12_04bbb_odBoxOk 6
      ⟨2229, 2357, 128, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_97 :
    m9t12_04bbb_odBoxOk 6
      ⟨2357, 2485, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_98 :
    m9t12_04bbb_odBoxOk 6
      ⟨2485, 2613, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_99 :
    m9t12_04bbb_odBoxOk 6
      ⟨2613, 2741, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_100 :
    m9t12_04bbb_odBoxOk 6
      ⟨2741, 2869, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_101 :
    m9t12_04bbb_odBoxOk 6
      ⟨2869, 2997, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_102 :
    m9t12_04bbb_odBoxOk 6
      ⟨2997, 3125, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_103 :
    m9t12_04bbb_odBoxOk 6
      ⟨3125, 3253, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_104 :
    m9t12_04bbb_odBoxOk 6
      ⟨3253, 3509, 128, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_105 :
    m9t12_04bbb_odBoxOk 6
      ⟨3509, 3765, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_106 :
    m9t12_04bbb_odBoxOk 6
      ⟨3765, 4021, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_107 :
    m9t12_04bbb_odBoxOk 6
      ⟨4021, 4277, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_108 :
    m9t12_04bbb_odBoxOk 6
      ⟨4277, 4533, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_109 :
    m9t12_04bbb_odBoxOk 6
      ⟨4533, 4789, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_110 :
    m9t12_04bbb_odBoxOk 6
      ⟨4789, 5045, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_111 :
    m9t12_04bbb_odBoxOk 6
      ⟨5045, 5301, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_112 :
    m9t12_04bbb_odBoxOk 6
      ⟨5301, 5813, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_113 :
    m9t12_04bbb_odBoxOk 6
      ⟨5813, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbb_pPos m9t12_04bbb_pNeg m9t12_04bbb_pPosCol m9t12_04bbb_pNegCol
      2067 2068 5625 5626 4000 6
      48 1
      1117 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbb_pPos m9t12_04bbb_pNeg m9t12_04bbb_pPosCol m9t12_04bbb_pNegCol
      2067 2068 5625 5626 4000 6
      48 1
      7 1 (m9t12_04bbb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_59 <|
  hr
private theorem m9t12_04bbb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbb_pPos m9t12_04bbb_pNeg m9t12_04bbb_pPosCol m9t12_04bbb_pNegCol
      2067 2068 5625 5626 4000 6
      48 1
      1117 128 m9t12_04bbb_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od6_113 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t12_04bbb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbb_pPos m9t12_04bbb_pNeg m9t12_04bbb_pPosCol m9t12_04bbb_pNegCol
      2067 2068 5625 5626 4000 6
      48 1
      7 1 m9t12_04bbb_od6_boxes = true :=
  m9t12_04bbb_od6_ok_s0 <|
  m9t12_04bbb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
