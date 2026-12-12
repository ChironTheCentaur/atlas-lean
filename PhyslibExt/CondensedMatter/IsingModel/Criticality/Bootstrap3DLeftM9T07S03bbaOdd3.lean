/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03bbaCore

/-!
# Mixed Odd Chunk 3 for `[0.516875,0.517]x[1.39775,1.397875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t07s_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03bba_od3_0 :
    m9t07s_03bba_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_1 :
    m9t07s_03bba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_2 :
    m9t07s_03bba_odBoxOk 3
      ⟨65, 66, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_3 :
    m9t07s_03bba_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_4 :
    m9t07s_03bba_odBoxOk 3
      ⟨67, 68, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_5 :
    m9t07s_03bba_odBoxOk 3
      ⟨68, 69, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_6 :
    m9t07s_03bba_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_7 :
    m9t07s_03bba_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_8 :
    m9t07s_03bba_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_9 :
    m9t07s_03bba_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_10 :
    m9t07s_03bba_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_11 :
    m9t07s_03bba_odBoxOk 3
      ⟨143, 144, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_12 :
    m9t07s_03bba_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_13 :
    m9t07s_03bba_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_14 :
    m9t07s_03bba_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_15 :
    m9t07s_03bba_odBoxOk 3
      ⟨582, 583, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_16 :
    m9t07s_03bba_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_17 :
    m9t07s_03bba_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_18 :
    m9t07s_03bba_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_19 :
    m9t07s_03bba_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_20 :
    m9t07s_03bba_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_21 :
    m9t07s_03bba_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_22 :
    m9t07s_03bba_odBoxOk 3
      ⟨589, 590, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_23 :
    m9t07s_03bba_odBoxOk 3
      ⟨590, 591, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_24 :
    m9t07s_03bba_odBoxOk 3
      ⟨1182, 1183, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_25 :
    m9t07s_03bba_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_26 :
    m9t07s_03bba_odBoxOk 3
      ⟨1184, 1185, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_27 :
    m9t07s_03bba_odBoxOk 3
      ⟨1185, 1186, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_28 :
    m9t07s_03bba_odBoxOk 3
      ⟨1186, 1187, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_29 :
    m9t07s_03bba_odBoxOk 3
      ⟨1187, 1188, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_30 :
    m9t07s_03bba_odBoxOk 3
      ⟨1188, 1189, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_31 :
    m9t07s_03bba_odBoxOk 3
      ⟨1189, 1190, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_32 :
    m9t07s_03bba_odBoxOk 3
      ⟨1190, 1191, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_33 :
    m9t07s_03bba_odBoxOk 3
      ⟨1191, 1192, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_34 :
    m9t07s_03bba_odBoxOk 3
      ⟨1192, 1193, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_35 :
    m9t07s_03bba_odBoxOk 3
      ⟨1193, 1195, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_36 :
    m9t07s_03bba_odBoxOk 3
      ⟨1195, 1197, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_37 :
    m9t07s_03bba_odBoxOk 3
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_38 :
    m9t07s_03bba_odBoxOk 3
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_39 :
    m9t07s_03bba_odBoxOk 3
      ⟨1201, 1203, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_40 :
    m9t07s_03bba_odBoxOk 3
      ⟨1203, 1207, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_41 :
    m9t07s_03bba_odBoxOk 3
      ⟨1207, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_42 :
    m9t07s_03bba_odBoxOk 3
      ⟨1211, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_43 :
    m9t07s_03bba_odBoxOk 3
      ⟨1215, 1219, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_44 :
    m9t07s_03bba_odBoxOk 3
      ⟨1219, 1223, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_45 :
    m9t07s_03bba_odBoxOk 3
      ⟨1223, 1227, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_46 :
    m9t07s_03bba_odBoxOk 3
      ⟨1227, 1235, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_47 :
    m9t07s_03bba_odBoxOk 3
      ⟨1235, 1243, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_48 :
    m9t07s_03bba_odBoxOk 3
      ⟨1243, 1251, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_49 :
    m9t07s_03bba_odBoxOk 3
      ⟨1251, 1259, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_50 :
    m9t07s_03bba_odBoxOk 3
      ⟨1259, 1267, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_51 :
    m9t07s_03bba_odBoxOk 3
      ⟨1267, 1275, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_52 :
    m9t07s_03bba_odBoxOk 3
      ⟨1275, 1283, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_53 :
    m9t07s_03bba_odBoxOk 3
      ⟨1283, 1299, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_54 :
    m9t07s_03bba_odBoxOk 3
      ⟨1299, 1315, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_55 :
    m9t07s_03bba_odBoxOk 3
      ⟨1315, 1331, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_56 :
    m9t07s_03bba_odBoxOk 3
      ⟨1331, 1347, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_57 :
    m9t07s_03bba_odBoxOk 3
      ⟨1347, 1363, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_58 :
    m9t07s_03bba_odBoxOk 3
      ⟨1363, 1379, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_59 :
    m9t07s_03bba_odBoxOk 3
      ⟨1379, 1395, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_60 :
    m9t07s_03bba_odBoxOk 3
      ⟨1395, 1411, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_61 :
    m9t07s_03bba_odBoxOk 3
      ⟨1411, 1427, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_62 :
    m9t07s_03bba_odBoxOk 3
      ⟨1427, 1459, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_63 :
    m9t07s_03bba_odBoxOk 3
      ⟨1459, 1491, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_64 :
    m9t07s_03bba_odBoxOk 3
      ⟨1491, 1523, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_65 :
    m9t07s_03bba_odBoxOk 3
      ⟨1523, 1555, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_66 :
    m9t07s_03bba_odBoxOk 3
      ⟨1555, 1587, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_67 :
    m9t07s_03bba_odBoxOk 3
      ⟨1587, 1619, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_68 :
    m9t07s_03bba_odBoxOk 3
      ⟨1619, 1651, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_69 :
    m9t07s_03bba_odBoxOk 3
      ⟨1651, 1683, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_70 :
    m9t07s_03bba_odBoxOk 3
      ⟨1683, 1715, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_71 :
    m9t07s_03bba_odBoxOk 3
      ⟨1715, 1747, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_72 :
    m9t07s_03bba_odBoxOk 3
      ⟨1747, 1779, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_73 :
    m9t07s_03bba_odBoxOk 3
      ⟨1779, 1811, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_74 :
    m9t07s_03bba_odBoxOk 3
      ⟨1811, 1843, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_75 :
    m9t07s_03bba_odBoxOk 3
      ⟨1843, 1875, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_76 :
    m9t07s_03bba_odBoxOk 3
      ⟨1875, 1907, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_77 :
    m9t07s_03bba_odBoxOk 3
      ⟨1907, 1939, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_78 :
    m9t07s_03bba_odBoxOk 3
      ⟨1939, 1971, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_79 :
    m9t07s_03bba_odBoxOk 3
      ⟨1971, 2003, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_80 :
    m9t07s_03bba_odBoxOk 3
      ⟨2003, 2035, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_81 :
    m9t07s_03bba_odBoxOk 3
      ⟨2035, 2067, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_82 :
    m9t07s_03bba_odBoxOk 3
      ⟨2067, 2099, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_83 :
    m9t07s_03bba_odBoxOk 3
      ⟨2099, 2131, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_84 :
    m9t07s_03bba_odBoxOk 3
      ⟨2131, 2163, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_85 :
    m9t07s_03bba_odBoxOk 3
      ⟨2163, 2179, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_86 :
    m9t07s_03bba_odBoxOk 3
      ⟨2179, 2195, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_87 :
    m9t07s_03bba_odBoxOk 3
      ⟨2195, 2211, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_88 :
    m9t07s_03bba_odBoxOk 3
      ⟨2211, 2227, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_89 :
    m9t07s_03bba_odBoxOk 3
      ⟨2227, 2243, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_90 :
    m9t07s_03bba_odBoxOk 3
      ⟨2243, 2259, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_91 :
    m9t07s_03bba_odBoxOk 3
      ⟨2259, 2275, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_92 :
    m9t07s_03bba_odBoxOk 3
      ⟨2275, 2291, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_93 :
    m9t07s_03bba_odBoxOk 3
      ⟨2291, 2307, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_94 :
    m9t07s_03bba_odBoxOk 3
      ⟨2307, 2323, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_95 :
    m9t07s_03bba_odBoxOk 3
      ⟨2323, 2339, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_96 :
    m9t07s_03bba_odBoxOk 3
      ⟨2339, 2355, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_97 :
    m9t07s_03bba_odBoxOk 3
      ⟨2355, 2371, 256, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_98 :
    m9t07s_03bba_odBoxOk 3
      ⟨2371, 2379, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_99 :
    m9t07s_03bba_odBoxOk 3
      ⟨2379, 2387, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_100 :
    m9t07s_03bba_odBoxOk 3
      ⟨2387, 2395, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_101 :
    m9t07s_03bba_odBoxOk 3
      ⟨2395, 2403, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_102 :
    m9t07s_03bba_odBoxOk 3
      ⟨2403, 2411, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_103 :
    m9t07s_03bba_odBoxOk 3
      ⟨2411, 2419, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_104 :
    m9t07s_03bba_odBoxOk 3
      ⟨2419, 2427, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_105 :
    m9t07s_03bba_odBoxOk 3
      ⟨2427, 2435, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_106 :
    m9t07s_03bba_odBoxOk 3
      ⟨2435, 2451, 256, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_107 :
    m9t07s_03bba_odBoxOk 3
      ⟨2451, 2467, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_108 :
    m9t07s_03bba_odBoxOk 3
      ⟨2467, 2483, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_109 :
    m9t07s_03bba_odBoxOk 3
      ⟨2483, 2499, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_110 :
    m9t07s_03bba_odBoxOk 3
      ⟨2499, 2515, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_111 :
    m9t07s_03bba_odBoxOk 3
      ⟨2515, 2531, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_112 :
    m9t07s_03bba_odBoxOk 3
      ⟨2531, 2547, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_113 :
    m9t07s_03bba_odBoxOk 3
      ⟨2547, 2563, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_114 :
    m9t07s_03bba_odBoxOk 3
      ⟨2563, 2579, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_115 :
    m9t07s_03bba_odBoxOk 3
      ⟨2579, 2595, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_116 :
    m9t07s_03bba_odBoxOk 3
      ⟨2595, 2627, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_117 :
    m9t07s_03bba_odBoxOk 3
      ⟨2627, 2659, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_118 :
    m9t07s_03bba_odBoxOk 3
      ⟨2659, 2691, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_119 :
    m9t07s_03bba_odBoxOk 3
      ⟨2691, 2723, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_120 :
    m9t07s_03bba_odBoxOk 3
      ⟨2723, 2755, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_121 :
    m9t07s_03bba_odBoxOk 3
      ⟨2755, 2787, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_122 :
    m9t07s_03bba_odBoxOk 3
      ⟨2787, 2819, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_123 :
    m9t07s_03bba_odBoxOk 3
      ⟨2819, 2851, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_124 :
    m9t07s_03bba_odBoxOk 3
      ⟨2851, 2883, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_125 :
    m9t07s_03bba_odBoxOk 3
      ⟨2883, 2915, 256, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_126 :
    m9t07s_03bba_odBoxOk 3
      ⟨2915, 2979, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_127 :
    m9t07s_03bba_odBoxOk 3
      ⟨2979, 3043, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_128 :
    m9t07s_03bba_odBoxOk 3
      ⟨3043, 3107, 256, 37, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_129 :
    m9t07s_03bba_odBoxOk 3
      ⟨3107, 3171, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_130 :
    m9t07s_03bba_odBoxOk 3
      ⟨3171, 3235, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_131 :
    m9t07s_03bba_odBoxOk 3
      ⟨3235, 3299, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_132 :
    m9t07s_03bba_odBoxOk 3
      ⟨3299, 3363, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_133 :
    m9t07s_03bba_odBoxOk 3
      ⟨3363, 3427, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_134 :
    m9t07s_03bba_odBoxOk 3
      ⟨3427, 3491, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_135 :
    m9t07s_03bba_odBoxOk 3
      ⟨3491, 3555, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_136 :
    m9t07s_03bba_odBoxOk 3
      ⟨3555, 3619, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_137 :
    m9t07s_03bba_odBoxOk 3
      ⟨3619, 3747, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_138 :
    m9t07s_03bba_odBoxOk 3
      ⟨3747, 3875, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_139 :
    m9t07s_03bba_odBoxOk 3
      ⟨3875, 4003, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_140 :
    m9t07s_03bba_odBoxOk 3
      ⟨4003, 4131, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_141 :
    m9t07s_03bba_odBoxOk 3
      ⟨4131, 4259, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_142 :
    m9t07s_03bba_odBoxOk 3
      ⟨4259, 4387, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_143 :
    m9t07s_03bba_odBoxOk 3
      ⟨4387, 4515, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_144 :
    m9t07s_03bba_odBoxOk 3
      ⟨4515, 4643, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_145 :
    m9t07s_03bba_odBoxOk 3
      ⟨4643, 4771, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_146 :
    m9t07s_03bba_odBoxOk 3
      ⟨4771, 4899, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_147 :
    m9t07s_03bba_odBoxOk 3
      ⟨4899, 5027, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_148 :
    m9t07s_03bba_odBoxOk 3
      ⟨5027, 5155, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_149 :
    m9t07s_03bba_odBoxOk 3
      ⟨5155, 5411, 256, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_150 :
    m9t07s_03bba_odBoxOk 3
      ⟨5411, 5667, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_151 :
    m9t07s_03bba_odBoxOk 3
      ⟨5667, 5923, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_152 :
    m9t07s_03bba_odBoxOk 3
      ⟨5923, 6179, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_153 :
    m9t07s_03bba_odBoxOk 3
      ⟨6179, 6435, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_154 :
    m9t07s_03bba_odBoxOk 3
      ⟨6435, 6691, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_155 :
    m9t07s_03bba_odBoxOk 3
      ⟨6691, 6947, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_156 :
    m9t07s_03bba_odBoxOk 3
      ⟨6947, 7203, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_157 :
    m9t07s_03bba_odBoxOk 3
      ⟨7203, 7459, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_158 :
    m9t07s_03bba_odBoxOk 3
      ⟨7459, 7715, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_159 :
    m9t07s_03bba_odBoxOk 3
      ⟨7715, 7971, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_160 :
    m9t07s_03bba_odBoxOk 3
      ⟨7971, 8227, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_161 :
    m9t07s_03bba_odBoxOk 3
      ⟨8227, 8739, 256, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_162 :
    m9t07s_03bba_odBoxOk 3
      ⟨8739, 9251, 256, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_163 :
    m9t07s_03bba_odBoxOk 3
      ⟨9251, 9763, 256, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_164 :
    m9t07s_03bba_odBoxOk 3
      ⟨9763, 10275, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_165 :
    m9t07s_03bba_odBoxOk 3
      ⟨10275, 10787, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_166 :
    m9t07s_03bba_odBoxOk 3
      ⟨10787, 11299, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_167 :
    m9t07s_03bba_odBoxOk 3
      ⟨22598, 23587, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_168 :
    m9t07s_03bba_odBoxOk 3
      ⟨23587, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 3
      48 1
      1395 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 3
      48 1
      4 1 (m9t07s_03bba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_59 <|
  hr
private theorem m9t07s_03bba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 3
      48 1
      2723 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 3
      48 1
      1395 256 (m9t07s_03bba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_119 <|
  hr
private theorem m9t07s_03bba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 3
      48 1
      2723 256 m9t07s_03bba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od3_168 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07s_03bba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 3
      48 1
      4 1 m9t07s_03bba_od3_boxes = true :=
  m9t07s_03bba_od3_ok_s0 <|
  m9t07s_03bba_od3_ok_s1 <|
  m9t07s_03bba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
