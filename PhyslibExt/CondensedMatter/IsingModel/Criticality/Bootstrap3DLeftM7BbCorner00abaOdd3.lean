/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abaCore

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.515]x[1.35375,1.354688]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7bbco_00aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00aba_od3_0 :
    m7bbco_00aba_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_1 :
    m7bbco_00aba_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_2 :
    m7bbco_00aba_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_3 :
    m7bbco_00aba_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_4 :
    m7bbco_00aba_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_5 :
    m7bbco_00aba_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_6 :
    m7bbco_00aba_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_7 :
    m7bbco_00aba_odBoxOk 3
      ⟨135, 136, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_8 :
    m7bbco_00aba_odBoxOk 3
      ⟨272, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_9 :
    m7bbco_00aba_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_10 :
    m7bbco_00aba_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_11 :
    m7bbco_00aba_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_12 :
    m7bbco_00aba_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_13 :
    m7bbco_00aba_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_14 :
    m7bbco_00aba_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_15 :
    m7bbco_00aba_odBoxOk 3
      ⟨279, 280, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_16 :
    m7bbco_00aba_odBoxOk 3
      ⟨280, 281, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_17 :
    m7bbco_00aba_odBoxOk 3
      ⟨562, 563, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_18 :
    m7bbco_00aba_odBoxOk 3
      ⟨563, 564, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_19 :
    m7bbco_00aba_odBoxOk 3
      ⟨564, 565, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_20 :
    m7bbco_00aba_odBoxOk 3
      ⟨565, 566, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_21 :
    m7bbco_00aba_odBoxOk 3
      ⟨566, 567, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_22 :
    m7bbco_00aba_odBoxOk 3
      ⟨567, 568, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_23 :
    m7bbco_00aba_odBoxOk 3
      ⟨568, 569, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_24 :
    m7bbco_00aba_odBoxOk 3
      ⟨569, 570, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_25 :
    m7bbco_00aba_odBoxOk 3
      ⟨570, 571, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_26 :
    m7bbco_00aba_odBoxOk 3
      ⟨571, 572, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_27 :
    m7bbco_00aba_odBoxOk 3
      ⟨572, 573, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_28 :
    m7bbco_00aba_odBoxOk 3
      ⟨573, 574, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_29 :
    m7bbco_00aba_odBoxOk 3
      ⟨574, 575, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_30 :
    m7bbco_00aba_odBoxOk 3
      ⟨575, 576, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_31 :
    m7bbco_00aba_odBoxOk 3
      ⟨1152, 1153, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_32 :
    m7bbco_00aba_odBoxOk 3
      ⟨1153, 1155, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_33 :
    m7bbco_00aba_odBoxOk 3
      ⟨1155, 1157, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_34 :
    m7bbco_00aba_odBoxOk 3
      ⟨1157, 1159, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_35 :
    m7bbco_00aba_odBoxOk 3
      ⟨1159, 1161, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_36 :
    m7bbco_00aba_odBoxOk 3
      ⟨1161, 1163, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_37 :
    m7bbco_00aba_odBoxOk 3
      ⟨1163, 1165, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_38 :
    m7bbco_00aba_odBoxOk 3
      ⟨1165, 1167, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_39 :
    m7bbco_00aba_odBoxOk 3
      ⟨1167, 1169, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_40 :
    m7bbco_00aba_odBoxOk 3
      ⟨1169, 1171, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_41 :
    m7bbco_00aba_odBoxOk 3
      ⟨1171, 1173, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_42 :
    m7bbco_00aba_odBoxOk 3
      ⟨1173, 1175, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_43 :
    m7bbco_00aba_odBoxOk 3
      ⟨1175, 1177, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_44 :
    m7bbco_00aba_odBoxOk 3
      ⟨1177, 1179, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_45 :
    m7bbco_00aba_odBoxOk 3
      ⟨1179, 1181, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_46 :
    m7bbco_00aba_odBoxOk 3
      ⟨1181, 1183, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_47 :
    m7bbco_00aba_odBoxOk 3
      ⟨1183, 1185, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_48 :
    m7bbco_00aba_odBoxOk 3
      ⟨1185, 1189, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_49 :
    m7bbco_00aba_odBoxOk 3
      ⟨1189, 1193, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_50 :
    m7bbco_00aba_odBoxOk 3
      ⟨1193, 1197, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_51 :
    m7bbco_00aba_odBoxOk 3
      ⟨1197, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_52 :
    m7bbco_00aba_odBoxOk 3
      ⟨1201, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_53 :
    m7bbco_00aba_odBoxOk 3
      ⟨1205, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_54 :
    m7bbco_00aba_odBoxOk 3
      ⟨1209, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_55 :
    m7bbco_00aba_odBoxOk 3
      ⟨1213, 1217, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_56 :
    m7bbco_00aba_odBoxOk 3
      ⟨1217, 1221, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_57 :
    m7bbco_00aba_odBoxOk 3
      ⟨1221, 1225, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_58 :
    m7bbco_00aba_odBoxOk 3
      ⟨1225, 1229, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_59 :
    m7bbco_00aba_odBoxOk 3
      ⟨1229, 1233, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_60 :
    m7bbco_00aba_odBoxOk 3
      ⟨1233, 1237, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_61 :
    m7bbco_00aba_odBoxOk 3
      ⟨1237, 1241, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_62 :
    m7bbco_00aba_odBoxOk 3
      ⟨1241, 1245, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_63 :
    m7bbco_00aba_odBoxOk 3
      ⟨1245, 1249, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_64 :
    m7bbco_00aba_odBoxOk 3
      ⟨1249, 1253, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_65 :
    m7bbco_00aba_odBoxOk 3
      ⟨1253, 1257, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_66 :
    m7bbco_00aba_odBoxOk 3
      ⟨1257, 1261, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_67 :
    m7bbco_00aba_odBoxOk 3
      ⟨1261, 1265, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_68 :
    m7bbco_00aba_odBoxOk 3
      ⟨1265, 1269, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_69 :
    m7bbco_00aba_odBoxOk 3
      ⟨1269, 1273, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_70 :
    m7bbco_00aba_odBoxOk 3
      ⟨1273, 1277, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_71 :
    m7bbco_00aba_odBoxOk 3
      ⟨1277, 1281, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_72 :
    m7bbco_00aba_odBoxOk 3
      ⟨1281, 1285, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_73 :
    m7bbco_00aba_odBoxOk 3
      ⟨1285, 1289, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_74 :
    m7bbco_00aba_odBoxOk 3
      ⟨1289, 1297, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_75 :
    m7bbco_00aba_odBoxOk 3
      ⟨1297, 1305, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_76 :
    m7bbco_00aba_odBoxOk 3
      ⟨1305, 1313, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_77 :
    m7bbco_00aba_odBoxOk 3
      ⟨1313, 1321, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_78 :
    m7bbco_00aba_odBoxOk 3
      ⟨1321, 1329, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_79 :
    m7bbco_00aba_odBoxOk 3
      ⟨1329, 1337, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_80 :
    m7bbco_00aba_odBoxOk 3
      ⟨1337, 1345, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_81 :
    m7bbco_00aba_odBoxOk 3
      ⟨1345, 1353, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_82 :
    m7bbco_00aba_odBoxOk 3
      ⟨1353, 1361, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_83 :
    m7bbco_00aba_odBoxOk 3
      ⟨1361, 1369, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_84 :
    m7bbco_00aba_odBoxOk 3
      ⟨1369, 1377, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_85 :
    m7bbco_00aba_odBoxOk 3
      ⟨1377, 1393, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_86 :
    m7bbco_00aba_odBoxOk 3
      ⟨1393, 1409, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_87 :
    m7bbco_00aba_odBoxOk 3
      ⟨1409, 1425, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_88 :
    m7bbco_00aba_odBoxOk 3
      ⟨1425, 1441, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_89 :
    m7bbco_00aba_odBoxOk 3
      ⟨1441, 1457, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_90 :
    m7bbco_00aba_odBoxOk 3
      ⟨1457, 1473, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_91 :
    m7bbco_00aba_odBoxOk 3
      ⟨1473, 1489, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_92 :
    m7bbco_00aba_odBoxOk 3
      ⟨1489, 1505, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_93 :
    m7bbco_00aba_odBoxOk 3
      ⟨1505, 1521, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_94 :
    m7bbco_00aba_odBoxOk 3
      ⟨1521, 1553, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_95 :
    m7bbco_00aba_odBoxOk 3
      ⟨1553, 1585, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_96 :
    m7bbco_00aba_odBoxOk 3
      ⟨1585, 1617, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_97 :
    m7bbco_00aba_odBoxOk 3
      ⟨1617, 1649, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_98 :
    m7bbco_00aba_odBoxOk 3
      ⟨1649, 1681, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_99 :
    m7bbco_00aba_odBoxOk 3
      ⟨1681, 1713, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_100 :
    m7bbco_00aba_odBoxOk 3
      ⟨1713, 1745, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_101 :
    m7bbco_00aba_odBoxOk 3
      ⟨1745, 1777, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_102 :
    m7bbco_00aba_odBoxOk 3
      ⟨1777, 1841, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_103 :
    m7bbco_00aba_odBoxOk 3
      ⟨1841, 1905, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_104 :
    m7bbco_00aba_odBoxOk 3
      ⟨1905, 1969, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_105 :
    m7bbco_00aba_odBoxOk 3
      ⟨1969, 2033, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_106 :
    m7bbco_00aba_odBoxOk 3
      ⟨2033, 2097, 256, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_107 :
    m7bbco_00aba_odBoxOk 3
      ⟨2097, 2161, 256, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_108 :
    m7bbco_00aba_odBoxOk 3
      ⟨2161, 2225, 256, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_109 :
    m7bbco_00aba_odBoxOk 3
      ⟨2225, 2289, 256, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_110 :
    m7bbco_00aba_odBoxOk 3
      ⟨2289, 2353, 256, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_111 :
    m7bbco_00aba_odBoxOk 3
      ⟨2353, 2481, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_112 :
    m7bbco_00aba_odBoxOk 3
      ⟨2481, 2609, 256, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_113 :
    m7bbco_00aba_odBoxOk 3
      ⟨2609, 2737, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_114 :
    m7bbco_00aba_odBoxOk 3
      ⟨2737, 2865, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_115 :
    m7bbco_00aba_odBoxOk 3
      ⟨2865, 2993, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_116 :
    m7bbco_00aba_odBoxOk 3
      ⟨2993, 3121, 256, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_117 :
    m7bbco_00aba_odBoxOk 3
      ⟨3121, 3249, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_118 :
    m7bbco_00aba_odBoxOk 3
      ⟨3249, 3377, 256, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_119 :
    m7bbco_00aba_odBoxOk 3
      ⟨3377, 3505, 256, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_120 :
    m7bbco_00aba_odBoxOk 3
      ⟨3505, 3761, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_121 :
    m7bbco_00aba_odBoxOk 3
      ⟨3761, 4017, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_122 :
    m7bbco_00aba_odBoxOk 3
      ⟨4017, 4273, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_123 :
    m7bbco_00aba_odBoxOk 3
      ⟨4273, 4529, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_124 :
    m7bbco_00aba_odBoxOk 3
      ⟨4529, 4785, 256, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_125 :
    m7bbco_00aba_odBoxOk 3
      ⟨4785, 5041, 256, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_126 :
    m7bbco_00aba_odBoxOk 3
      ⟨5041, 5297, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_127 :
    m7bbco_00aba_odBoxOk 3
      ⟨5297, 5553, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_128 :
    m7bbco_00aba_odBoxOk 3
      ⟨5553, 5809, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_129 :
    m7bbco_00aba_odBoxOk 3
      ⟨5809, 6321, 256, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_130 :
    m7bbco_00aba_odBoxOk 3
      ⟨6321, 6833, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_131 :
    m7bbco_00aba_odBoxOk 3
      ⟨6833, 7345, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_132 :
    m7bbco_00aba_odBoxOk 3
      ⟨7345, 7857, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_133 :
    m7bbco_00aba_odBoxOk 3
      ⟨7857, 8369, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_134 :
    m7bbco_00aba_odBoxOk 3
      ⟨8369, 8881, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_135 :
    m7bbco_00aba_odBoxOk 3
      ⟨8881, 9393, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_136 :
    m7bbco_00aba_odBoxOk 3
      ⟨9393, 9905, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_137 :
    m7bbco_00aba_odBoxOk 3
      ⟨9905, 10417, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_138 :
    m7bbco_00aba_odBoxOk 3
      ⟨10417, 11441, 256, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_139 :
    m7bbco_00aba_odBoxOk 3
      ⟨11441, 12288, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 3
      48 1
      1233 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 3
      48 1
      4 1 (m7bbco_00aba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_59 <|
  hr
private theorem m7bbco_00aba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 3
      48 1
      3505 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 3
      48 1
      1233 256 (m7bbco_00aba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_119 <|
  hr
private theorem m7bbco_00aba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 3
      48 1
      3505 256 m7bbco_00aba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od3_139 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbco_00aba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 3
      48 1
      4 1 m7bbco_00aba_od3_boxes = true :=
  m7bbco_00aba_od3_ok_s0 <|
  m7bbco_00aba_od3_ok_s1 <|
  m7bbco_00aba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
