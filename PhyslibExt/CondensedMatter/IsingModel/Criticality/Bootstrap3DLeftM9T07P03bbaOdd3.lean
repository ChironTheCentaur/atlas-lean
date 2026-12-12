/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbaCore

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.517]x[1.397,1.39725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t07p_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_03bba_od3_0 :
    m9t07p_03bba_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_1 :
    m9t07p_03bba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_2 :
    m9t07p_03bba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_3 :
    m9t07p_03bba_odBoxOk 3
      ⟨131, 133, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_4 :
    m9t07p_03bba_odBoxOk 3
      ⟨133, 135, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_5 :
    m9t07p_03bba_odBoxOk 3
      ⟨135, 137, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_6 :
    m9t07p_03bba_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_7 :
    m9t07p_03bba_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_8 :
    m9t07p_03bba_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_9 :
    m9t07p_03bba_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_10 :
    m9t07p_03bba_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_11 :
    m9t07p_03bba_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_12 :
    m9t07p_03bba_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_13 :
    m9t07p_03bba_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_14 :
    m9t07p_03bba_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_15 :
    m9t07p_03bba_odBoxOk 3
      ⟨580, 581, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_16 :
    m9t07p_03bba_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_17 :
    m9t07p_03bba_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_18 :
    m9t07p_03bba_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_19 :
    m9t07p_03bba_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_20 :
    m9t07p_03bba_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_21 :
    m9t07p_03bba_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_22 :
    m9t07p_03bba_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_23 :
    m9t07p_03bba_odBoxOk 3
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_24 :
    m9t07p_03bba_odBoxOk 3
      ⟨589, 590, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_25 :
    m9t07p_03bba_odBoxOk 3
      ⟨1180, 1181, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_26 :
    m9t07p_03bba_odBoxOk 3
      ⟨1181, 1182, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_27 :
    m9t07p_03bba_odBoxOk 3
      ⟨1182, 1183, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_28 :
    m9t07p_03bba_odBoxOk 3
      ⟨1183, 1184, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_29 :
    m9t07p_03bba_odBoxOk 3
      ⟨1184, 1185, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_30 :
    m9t07p_03bba_odBoxOk 3
      ⟨1185, 1186, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_31 :
    m9t07p_03bba_odBoxOk 3
      ⟨1186, 1187, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_32 :
    m9t07p_03bba_odBoxOk 3
      ⟨1187, 1188, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_33 :
    m9t07p_03bba_odBoxOk 3
      ⟨1188, 1189, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_34 :
    m9t07p_03bba_odBoxOk 3
      ⟨1189, 1190, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_35 :
    m9t07p_03bba_odBoxOk 3
      ⟨1190, 1191, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_36 :
    m9t07p_03bba_odBoxOk 3
      ⟨1191, 1193, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_37 :
    m9t07p_03bba_odBoxOk 3
      ⟨1193, 1195, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_38 :
    m9t07p_03bba_odBoxOk 3
      ⟨1195, 1197, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_39 :
    m9t07p_03bba_odBoxOk 3
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_40 :
    m9t07p_03bba_odBoxOk 3
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_41 :
    m9t07p_03bba_odBoxOk 3
      ⟨1201, 1203, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_42 :
    m9t07p_03bba_odBoxOk 3
      ⟨1203, 1207, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_43 :
    m9t07p_03bba_odBoxOk 3
      ⟨1207, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_44 :
    m9t07p_03bba_odBoxOk 3
      ⟨1211, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_45 :
    m9t07p_03bba_odBoxOk 3
      ⟨1215, 1219, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_46 :
    m9t07p_03bba_odBoxOk 3
      ⟨1219, 1223, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_47 :
    m9t07p_03bba_odBoxOk 3
      ⟨1223, 1227, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_48 :
    m9t07p_03bba_odBoxOk 3
      ⟨1227, 1231, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_49 :
    m9t07p_03bba_odBoxOk 3
      ⟨1231, 1239, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_50 :
    m9t07p_03bba_odBoxOk 3
      ⟨1239, 1247, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_51 :
    m9t07p_03bba_odBoxOk 3
      ⟨1247, 1255, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_52 :
    m9t07p_03bba_odBoxOk 3
      ⟨1255, 1263, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_53 :
    m9t07p_03bba_odBoxOk 3
      ⟨1263, 1271, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_54 :
    m9t07p_03bba_odBoxOk 3
      ⟨1271, 1279, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_55 :
    m9t07p_03bba_odBoxOk 3
      ⟨1279, 1287, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_56 :
    m9t07p_03bba_odBoxOk 3
      ⟨1287, 1303, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_57 :
    m9t07p_03bba_odBoxOk 3
      ⟨1303, 1319, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_58 :
    m9t07p_03bba_odBoxOk 3
      ⟨1319, 1335, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_59 :
    m9t07p_03bba_odBoxOk 3
      ⟨1335, 1351, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_60 :
    m9t07p_03bba_odBoxOk 3
      ⟨1351, 1367, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_61 :
    m9t07p_03bba_odBoxOk 3
      ⟨1367, 1383, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_62 :
    m9t07p_03bba_odBoxOk 3
      ⟨1383, 1399, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_63 :
    m9t07p_03bba_odBoxOk 3
      ⟨1399, 1415, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_64 :
    m9t07p_03bba_odBoxOk 3
      ⟨1415, 1431, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_65 :
    m9t07p_03bba_odBoxOk 3
      ⟨1431, 1447, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_66 :
    m9t07p_03bba_odBoxOk 3
      ⟨1447, 1463, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_67 :
    m9t07p_03bba_odBoxOk 3
      ⟨1463, 1495, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_68 :
    m9t07p_03bba_odBoxOk 3
      ⟨1495, 1527, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_69 :
    m9t07p_03bba_odBoxOk 3
      ⟨1527, 1559, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_70 :
    m9t07p_03bba_odBoxOk 3
      ⟨1559, 1591, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_71 :
    m9t07p_03bba_odBoxOk 3
      ⟨1591, 1623, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_72 :
    m9t07p_03bba_odBoxOk 3
      ⟨1623, 1655, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_73 :
    m9t07p_03bba_odBoxOk 3
      ⟨1655, 1687, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_74 :
    m9t07p_03bba_odBoxOk 3
      ⟨1687, 1719, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_75 :
    m9t07p_03bba_odBoxOk 3
      ⟨1719, 1751, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_76 :
    m9t07p_03bba_odBoxOk 3
      ⟨1751, 1783, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_77 :
    m9t07p_03bba_odBoxOk 3
      ⟨1783, 1815, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_78 :
    m9t07p_03bba_odBoxOk 3
      ⟨1815, 1847, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_79 :
    m9t07p_03bba_odBoxOk 3
      ⟨1847, 1879, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_80 :
    m9t07p_03bba_odBoxOk 3
      ⟨1879, 1911, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_81 :
    m9t07p_03bba_odBoxOk 3
      ⟨1911, 1943, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_82 :
    m9t07p_03bba_odBoxOk 3
      ⟨1943, 1975, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_83 :
    m9t07p_03bba_odBoxOk 3
      ⟨1975, 2007, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_84 :
    m9t07p_03bba_odBoxOk 3
      ⟨2007, 2039, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_85 :
    m9t07p_03bba_odBoxOk 3
      ⟨2039, 2071, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_86 :
    m9t07p_03bba_odBoxOk 3
      ⟨2071, 2103, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_87 :
    m9t07p_03bba_odBoxOk 3
      ⟨2103, 2119, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_88 :
    m9t07p_03bba_odBoxOk 3
      ⟨2119, 2135, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_89 :
    m9t07p_03bba_odBoxOk 3
      ⟨2135, 2151, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_90 :
    m9t07p_03bba_odBoxOk 3
      ⟨2151, 2167, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_91 :
    m9t07p_03bba_odBoxOk 3
      ⟨2167, 2183, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_92 :
    m9t07p_03bba_odBoxOk 3
      ⟨2183, 2199, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_93 :
    m9t07p_03bba_odBoxOk 3
      ⟨2199, 2215, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_94 :
    m9t07p_03bba_odBoxOk 3
      ⟨2215, 2231, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_95 :
    m9t07p_03bba_odBoxOk 3
      ⟨2231, 2247, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_96 :
    m9t07p_03bba_odBoxOk 3
      ⟨2247, 2263, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_97 :
    m9t07p_03bba_odBoxOk 3
      ⟨2263, 2279, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_98 :
    m9t07p_03bba_odBoxOk 3
      ⟨2279, 2295, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_99 :
    m9t07p_03bba_odBoxOk 3
      ⟨2295, 2311, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_100 :
    m9t07p_03bba_odBoxOk 3
      ⟨2311, 2327, 256, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_101 :
    m9t07p_03bba_odBoxOk 3
      ⟨2327, 2335, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_102 :
    m9t07p_03bba_odBoxOk 3
      ⟨2335, 2343, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_103 :
    m9t07p_03bba_odBoxOk 3
      ⟨2343, 2351, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_104 :
    m9t07p_03bba_odBoxOk 3
      ⟨2351, 2359, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_105 :
    m9t07p_03bba_odBoxOk 3
      ⟨2359, 2367, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_106 :
    m9t07p_03bba_odBoxOk 3
      ⟨2367, 2375, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_107 :
    m9t07p_03bba_odBoxOk 3
      ⟨2375, 2383, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_108 :
    m9t07p_03bba_odBoxOk 3
      ⟨2383, 2391, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_109 :
    m9t07p_03bba_odBoxOk 3
      ⟨2391, 2399, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_110 :
    m9t07p_03bba_odBoxOk 3
      ⟨2399, 2407, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_111 :
    m9t07p_03bba_odBoxOk 3
      ⟨2407, 2415, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_112 :
    m9t07p_03bba_odBoxOk 3
      ⟨2415, 2423, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_113 :
    m9t07p_03bba_odBoxOk 3
      ⟨2423, 2431, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_114 :
    m9t07p_03bba_odBoxOk 3
      ⟨2431, 2439, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_115 :
    m9t07p_03bba_odBoxOk 3
      ⟨2439, 2447, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_116 :
    m9t07p_03bba_odBoxOk 3
      ⟨2447, 2455, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_117 :
    m9t07p_03bba_odBoxOk 3
      ⟨2455, 2463, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_118 :
    m9t07p_03bba_odBoxOk 3
      ⟨2463, 2479, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_119 :
    m9t07p_03bba_odBoxOk 3
      ⟨2479, 2495, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_120 :
    m9t07p_03bba_odBoxOk 3
      ⟨2495, 2511, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_121 :
    m9t07p_03bba_odBoxOk 3
      ⟨2511, 2527, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_122 :
    m9t07p_03bba_odBoxOk 3
      ⟨2527, 2543, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_123 :
    m9t07p_03bba_odBoxOk 3
      ⟨2543, 2559, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_124 :
    m9t07p_03bba_odBoxOk 3
      ⟨2559, 2575, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_125 :
    m9t07p_03bba_odBoxOk 3
      ⟨2575, 2591, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_126 :
    m9t07p_03bba_odBoxOk 3
      ⟨2591, 2607, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_127 :
    m9t07p_03bba_odBoxOk 3
      ⟨2607, 2639, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_128 :
    m9t07p_03bba_odBoxOk 3
      ⟨2639, 2671, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_129 :
    m9t07p_03bba_odBoxOk 3
      ⟨2671, 2703, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_130 :
    m9t07p_03bba_odBoxOk 3
      ⟨2703, 2735, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_131 :
    m9t07p_03bba_odBoxOk 3
      ⟨2735, 2767, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_132 :
    m9t07p_03bba_odBoxOk 3
      ⟨2767, 2799, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_133 :
    m9t07p_03bba_odBoxOk 3
      ⟨2799, 2831, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_134 :
    m9t07p_03bba_odBoxOk 3
      ⟨2831, 2863, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_135 :
    m9t07p_03bba_odBoxOk 3
      ⟨2863, 2895, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_136 :
    m9t07p_03bba_odBoxOk 3
      ⟨2895, 2927, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_137 :
    m9t07p_03bba_odBoxOk 3
      ⟨2927, 2959, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_138 :
    m9t07p_03bba_odBoxOk 3
      ⟨2959, 3023, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_139 :
    m9t07p_03bba_odBoxOk 3
      ⟨3023, 3087, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_140 :
    m9t07p_03bba_odBoxOk 3
      ⟨3087, 3151, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_141 :
    m9t07p_03bba_odBoxOk 3
      ⟨3151, 3215, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_142 :
    m9t07p_03bba_odBoxOk 3
      ⟨3215, 3279, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_143 :
    m9t07p_03bba_odBoxOk 3
      ⟨3279, 3343, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_144 :
    m9t07p_03bba_odBoxOk 3
      ⟨3343, 3407, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_145 :
    m9t07p_03bba_odBoxOk 3
      ⟨3407, 3471, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_146 :
    m9t07p_03bba_odBoxOk 3
      ⟨3471, 3535, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_147 :
    m9t07p_03bba_odBoxOk 3
      ⟨3535, 3599, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_148 :
    m9t07p_03bba_odBoxOk 3
      ⟨3599, 3663, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_149 :
    m9t07p_03bba_odBoxOk 3
      ⟨3663, 3727, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_150 :
    m9t07p_03bba_odBoxOk 3
      ⟨3727, 3855, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_151 :
    m9t07p_03bba_odBoxOk 3
      ⟨3855, 3983, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_152 :
    m9t07p_03bba_odBoxOk 3
      ⟨3983, 4111, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_153 :
    m9t07p_03bba_odBoxOk 3
      ⟨4111, 4239, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_154 :
    m9t07p_03bba_odBoxOk 3
      ⟨4239, 4367, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_155 :
    m9t07p_03bba_odBoxOk 3
      ⟨4367, 4495, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_156 :
    m9t07p_03bba_odBoxOk 3
      ⟨4495, 4623, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_157 :
    m9t07p_03bba_odBoxOk 3
      ⟨4623, 4751, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_158 :
    m9t07p_03bba_odBoxOk 3
      ⟨4751, 4879, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_159 :
    m9t07p_03bba_odBoxOk 3
      ⟨4879, 5007, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_160 :
    m9t07p_03bba_odBoxOk 3
      ⟨5007, 5135, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_161 :
    m9t07p_03bba_odBoxOk 3
      ⟨5135, 5263, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_162 :
    m9t07p_03bba_odBoxOk 3
      ⟨5263, 5519, 256, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_163 :
    m9t07p_03bba_odBoxOk 3
      ⟨5519, 5775, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_164 :
    m9t07p_03bba_odBoxOk 3
      ⟨5775, 6031, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_165 :
    m9t07p_03bba_odBoxOk 3
      ⟨6031, 6287, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_166 :
    m9t07p_03bba_odBoxOk 3
      ⟨6287, 6543, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_167 :
    m9t07p_03bba_odBoxOk 3
      ⟨6543, 6799, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_168 :
    m9t07p_03bba_odBoxOk 3
      ⟨6799, 7055, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_169 :
    m9t07p_03bba_odBoxOk 3
      ⟨7055, 7311, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_170 :
    m9t07p_03bba_odBoxOk 3
      ⟨7311, 7567, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_171 :
    m9t07p_03bba_odBoxOk 3
      ⟨7567, 7823, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_172 :
    m9t07p_03bba_odBoxOk 3
      ⟨7823, 8079, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_173 :
    m9t07p_03bba_odBoxOk 3
      ⟨8079, 8335, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_174 :
    m9t07p_03bba_odBoxOk 3
      ⟨8335, 8591, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_175 :
    m9t07p_03bba_odBoxOk 3
      ⟨8591, 8847, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_176 :
    m9t07p_03bba_odBoxOk 3
      ⟨8847, 9359, 256, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_177 :
    m9t07p_03bba_odBoxOk 3
      ⟨9359, 9871, 256, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_178 :
    m9t07p_03bba_odBoxOk 3
      ⟨9871, 10383, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_179 :
    m9t07p_03bba_odBoxOk 3
      ⟨10383, 10895, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_180 :
    m9t07p_03bba_odBoxOk 3
      ⟨10895, 11407, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_181 :
    m9t07p_03bba_odBoxOk 3
      ⟨22814, 23695, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_182 :
    m9t07p_03bba_odBoxOk 3
      ⟨23695, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bba_pPos m9t07p_03bba_pNeg m9t07p_03bba_pPosCol m9t07p_03bba_pNegCol
      2067 2068 5588 5589 4000 3
      48 1
      1351 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bba_pPos m9t07p_03bba_pNeg m9t07p_03bba_pPosCol m9t07p_03bba_pNegCol
      2067 2068 5588 5589 4000 3
      48 1
      4 1 (m9t07p_03bba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_59 <|
  hr
private theorem m9t07p_03bba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bba_pPos m9t07p_03bba_pNeg m9t07p_03bba_pPosCol m9t07p_03bba_pNegCol
      2067 2068 5588 5589 4000 3
      48 1
      2495 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bba_pPos m9t07p_03bba_pNeg m9t07p_03bba_pPosCol m9t07p_03bba_pNegCol
      2067 2068 5588 5589 4000 3
      48 1
      1351 256 (m9t07p_03bba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_119 <|
  hr
private theorem m9t07p_03bba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bba_pPos m9t07p_03bba_pNeg m9t07p_03bba_pPosCol m9t07p_03bba_pNegCol
      2067 2068 5588 5589 4000 3
      48 1
      10895 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bba_pPos m9t07p_03bba_pNeg m9t07p_03bba_pPosCol m9t07p_03bba_pNegCol
      2067 2068 5588 5589 4000 3
      48 1
      2495 256 (m9t07p_03bba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_179 <|
  hr
private theorem m9t07p_03bba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bba_pPos m9t07p_03bba_pNeg m9t07p_03bba_pPosCol m9t07p_03bba_pNegCol
      2067 2068 5588 5589 4000 3
      48 1
      10895 256 m9t07p_03bba_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bba_od3_182 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_03bba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bba_pPos m9t07p_03bba_pNeg m9t07p_03bba_pPosCol m9t07p_03bba_pNegCol
      2067 2068 5588 5589 4000 3
      48 1
      4 1 m9t07p_03bba_od3_boxes = true :=
  m9t07p_03bba_od3_ok_s0 <|
  m9t07p_03bba_od3_ok_s1 <|
  m9t07p_03bba_od3_ok_s2 <|
  m9t07p_03bba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
