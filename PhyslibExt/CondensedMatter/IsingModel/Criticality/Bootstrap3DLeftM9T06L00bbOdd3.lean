/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06L00bbCore

/-!
# Mixed Odd Chunk 3 for `[0.516875,0.517]x[1.39425,1.3945]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t06l_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06l_00bb_od3_0 :
    m9t06l_00bb_odBoxOk 3
      ⟨512, 513, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_1 :
    m9t06l_00bb_odBoxOk 3
      ⟨513, 515, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_2 :
    m9t06l_00bb_odBoxOk 3
      ⟨515, 519, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_3 :
    m9t06l_00bb_odBoxOk 3
      ⟨519, 523, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_4 :
    m9t06l_00bb_odBoxOk 3
      ⟨523, 527, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_5 :
    m9t06l_00bb_odBoxOk 3
      ⟨527, 531, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_6 :
    m9t06l_00bb_odBoxOk 3
      ⟨531, 535, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_7 :
    m9t06l_00bb_odBoxOk 3
      ⟨535, 539, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_8 :
    m9t06l_00bb_odBoxOk 3
      ⟨539, 543, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_9 :
    m9t06l_00bb_odBoxOk 3
      ⟨543, 547, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_10 :
    m9t06l_00bb_odBoxOk 3
      ⟨547, 551, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_11 :
    m9t06l_00bb_odBoxOk 3
      ⟨551, 555, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_12 :
    m9t06l_00bb_odBoxOk 3
      ⟨555, 559, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_13 :
    m9t06l_00bb_odBoxOk 3
      ⟨559, 563, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_14 :
    m9t06l_00bb_odBoxOk 3
      ⟨563, 565, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_15 :
    m9t06l_00bb_odBoxOk 3
      ⟨565, 567, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_16 :
    m9t06l_00bb_odBoxOk 3
      ⟨567, 569, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_17 :
    m9t06l_00bb_odBoxOk 3
      ⟨569, 571, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_18 :
    m9t06l_00bb_odBoxOk 3
      ⟨571, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_19 :
    m9t06l_00bb_odBoxOk 3
      ⟨573, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_20 :
    m9t06l_00bb_odBoxOk 3
      ⟨575, 577, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_21 :
    m9t06l_00bb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_22 :
    m9t06l_00bb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_23 :
    m9t06l_00bb_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_24 :
    m9t06l_00bb_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_25 :
    m9t06l_00bb_odBoxOk 3
      ⟨581, 582, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_26 :
    m9t06l_00bb_odBoxOk 3
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_27 :
    m9t06l_00bb_odBoxOk 3
      ⟨583, 584, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_28 :
    m9t06l_00bb_odBoxOk 3
      ⟨584, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_29 :
    m9t06l_00bb_odBoxOk 3
      ⟨1170, 1171, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_30 :
    m9t06l_00bb_odBoxOk 3
      ⟨1171, 1172, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_31 :
    m9t06l_00bb_odBoxOk 3
      ⟨1172, 1173, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_32 :
    m9t06l_00bb_odBoxOk 3
      ⟨1173, 1174, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_33 :
    m9t06l_00bb_odBoxOk 3
      ⟨1174, 1175, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_34 :
    m9t06l_00bb_odBoxOk 3
      ⟨1175, 1176, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_35 :
    m9t06l_00bb_odBoxOk 3
      ⟨1176, 1177, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_36 :
    m9t06l_00bb_odBoxOk 3
      ⟨1177, 1178, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_37 :
    m9t06l_00bb_odBoxOk 3
      ⟨1178, 1179, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_38 :
    m9t06l_00bb_odBoxOk 3
      ⟨1179, 1180, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_39 :
    m9t06l_00bb_odBoxOk 3
      ⟨1180, 1181, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_40 :
    m9t06l_00bb_odBoxOk 3
      ⟨2362, 2363, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_41 :
    m9t06l_00bb_odBoxOk 3
      ⟨2363, 2364, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_42 :
    m9t06l_00bb_odBoxOk 3
      ⟨2364, 2365, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_43 :
    m9t06l_00bb_odBoxOk 3
      ⟨2365, 2366, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_44 :
    m9t06l_00bb_odBoxOk 3
      ⟨2366, 2367, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_45 :
    m9t06l_00bb_odBoxOk 3
      ⟨2367, 2368, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_46 :
    m9t06l_00bb_odBoxOk 3
      ⟨2368, 2369, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_47 :
    m9t06l_00bb_odBoxOk 3
      ⟨2369, 2370, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_48 :
    m9t06l_00bb_odBoxOk 3
      ⟨2370, 2371, 512, 50, 20, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_49 :
    m9t06l_00bb_odBoxOk 3
      ⟨4742, 4743, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_50 :
    m9t06l_00bb_odBoxOk 3
      ⟨4743, 4744, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_51 :
    m9t06l_00bb_odBoxOk 3
      ⟨4744, 4745, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_52 :
    m9t06l_00bb_odBoxOk 3
      ⟨4745, 4746, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_53 :
    m9t06l_00bb_odBoxOk 3
      ⟨4746, 4747, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_54 :
    m9t06l_00bb_odBoxOk 3
      ⟨4747, 4748, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_55 :
    m9t06l_00bb_odBoxOk 3
      ⟨4748, 4749, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_56 :
    m9t06l_00bb_odBoxOk 3
      ⟨4749, 4750, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_57 :
    m9t06l_00bb_odBoxOk 3
      ⟨4750, 4751, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_58 :
    m9t06l_00bb_odBoxOk 3
      ⟨4751, 4752, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_59 :
    m9t06l_00bb_odBoxOk 3
      ⟨4752, 4753, 1024, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_60 :
    m9t06l_00bb_odBoxOk 3
      ⟨4753, 4754, 1024, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_61 :
    m9t06l_00bb_odBoxOk 3
      ⟨2377, 2378, 512, 50, 20, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_62 :
    m9t06l_00bb_odBoxOk 3
      ⟨2378, 2379, 512, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_63 :
    m9t06l_00bb_odBoxOk 3
      ⟨2379, 2380, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_64 :
    m9t06l_00bb_odBoxOk 3
      ⟨2380, 2381, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_65 :
    m9t06l_00bb_odBoxOk 3
      ⟨2381, 2382, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_66 :
    m9t06l_00bb_odBoxOk 3
      ⟨2382, 2383, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_67 :
    m9t06l_00bb_odBoxOk 3
      ⟨2383, 2384, 512, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_68 :
    m9t06l_00bb_odBoxOk 3
      ⟨1192, 1193, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_69 :
    m9t06l_00bb_odBoxOk 3
      ⟨1193, 1194, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_70 :
    m9t06l_00bb_odBoxOk 3
      ⟨1194, 1195, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_71 :
    m9t06l_00bb_odBoxOk 3
      ⟨1195, 1196, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_72 :
    m9t06l_00bb_odBoxOk 3
      ⟨1196, 1197, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_73 :
    m9t06l_00bb_odBoxOk 3
      ⟨1197, 1198, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_74 :
    m9t06l_00bb_odBoxOk 3
      ⟨1198, 1199, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_75 :
    m9t06l_00bb_odBoxOk 3
      ⟨1199, 1200, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_76 :
    m9t06l_00bb_odBoxOk 3
      ⟨1200, 1201, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_77 :
    m9t06l_00bb_odBoxOk 3
      ⟨1201, 1203, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_78 :
    m9t06l_00bb_odBoxOk 3
      ⟨1203, 1205, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_79 :
    m9t06l_00bb_odBoxOk 3
      ⟨1205, 1207, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_80 :
    m9t06l_00bb_odBoxOk 3
      ⟨1207, 1209, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_81 :
    m9t06l_00bb_odBoxOk 3
      ⟨1209, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_82 :
    m9t06l_00bb_odBoxOk 3
      ⟨1211, 1213, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_83 :
    m9t06l_00bb_odBoxOk 3
      ⟨1213, 1215, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_84 :
    m9t06l_00bb_odBoxOk 3
      ⟨1215, 1217, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_85 :
    m9t06l_00bb_odBoxOk 3
      ⟨1217, 1219, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_86 :
    m9t06l_00bb_odBoxOk 3
      ⟨1219, 1221, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_87 :
    m9t06l_00bb_odBoxOk 3
      ⟨1221, 1223, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_88 :
    m9t06l_00bb_odBoxOk 3
      ⟨1223, 1225, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_89 :
    m9t06l_00bb_odBoxOk 3
      ⟨1225, 1229, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_90 :
    m9t06l_00bb_odBoxOk 3
      ⟨1229, 1233, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_91 :
    m9t06l_00bb_odBoxOk 3
      ⟨1233, 1237, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_92 :
    m9t06l_00bb_odBoxOk 3
      ⟨1237, 1241, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_93 :
    m9t06l_00bb_odBoxOk 3
      ⟨1241, 1245, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_94 :
    m9t06l_00bb_odBoxOk 3
      ⟨1245, 1249, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_95 :
    m9t06l_00bb_odBoxOk 3
      ⟨1249, 1253, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_96 :
    m9t06l_00bb_odBoxOk 3
      ⟨1253, 1257, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_97 :
    m9t06l_00bb_odBoxOk 3
      ⟨1257, 1261, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_98 :
    m9t06l_00bb_odBoxOk 3
      ⟨1261, 1265, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_99 :
    m9t06l_00bb_odBoxOk 3
      ⟨1265, 1269, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_100 :
    m9t06l_00bb_odBoxOk 3
      ⟨1269, 1273, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_101 :
    m9t06l_00bb_odBoxOk 3
      ⟨1273, 1277, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_102 :
    m9t06l_00bb_odBoxOk 3
      ⟨1277, 1281, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_103 :
    m9t06l_00bb_odBoxOk 3
      ⟨1281, 1285, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_104 :
    m9t06l_00bb_odBoxOk 3
      ⟨1285, 1289, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_105 :
    m9t06l_00bb_odBoxOk 3
      ⟨1289, 1297, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_106 :
    m9t06l_00bb_odBoxOk 3
      ⟨1297, 1305, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_107 :
    m9t06l_00bb_odBoxOk 3
      ⟨1305, 1313, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_108 :
    m9t06l_00bb_odBoxOk 3
      ⟨1313, 1321, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_109 :
    m9t06l_00bb_odBoxOk 3
      ⟨1321, 1329, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_110 :
    m9t06l_00bb_odBoxOk 3
      ⟨1329, 1337, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_111 :
    m9t06l_00bb_odBoxOk 3
      ⟨1337, 1345, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_112 :
    m9t06l_00bb_odBoxOk 3
      ⟨1345, 1353, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_113 :
    m9t06l_00bb_odBoxOk 3
      ⟨1353, 1361, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_114 :
    m9t06l_00bb_odBoxOk 3
      ⟨1361, 1369, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_115 :
    m9t06l_00bb_odBoxOk 3
      ⟨1369, 1377, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_116 :
    m9t06l_00bb_odBoxOk 3
      ⟨1377, 1385, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_117 :
    m9t06l_00bb_odBoxOk 3
      ⟨1385, 1393, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_118 :
    m9t06l_00bb_odBoxOk 3
      ⟨1393, 1401, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_119 :
    m9t06l_00bb_odBoxOk 3
      ⟨1401, 1409, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_120 :
    m9t06l_00bb_odBoxOk 3
      ⟨1409, 1417, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_121 :
    m9t06l_00bb_odBoxOk 3
      ⟨1417, 1425, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_122 :
    m9t06l_00bb_odBoxOk 3
      ⟨1425, 1433, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_123 :
    m9t06l_00bb_odBoxOk 3
      ⟨1433, 1441, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_124 :
    m9t06l_00bb_odBoxOk 3
      ⟨1441, 1449, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_125 :
    m9t06l_00bb_odBoxOk 3
      ⟨1449, 1457, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_126 :
    m9t06l_00bb_odBoxOk 3
      ⟨1457, 1465, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_127 :
    m9t06l_00bb_odBoxOk 3
      ⟨1465, 1473, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_128 :
    m9t06l_00bb_odBoxOk 3
      ⟨1473, 1481, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_129 :
    m9t06l_00bb_odBoxOk 3
      ⟨1481, 1489, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_130 :
    m9t06l_00bb_odBoxOk 3
      ⟨1489, 1497, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_131 :
    m9t06l_00bb_odBoxOk 3
      ⟨1497, 1505, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_132 :
    m9t06l_00bb_odBoxOk 3
      ⟨1505, 1513, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_133 :
    m9t06l_00bb_odBoxOk 3
      ⟨1513, 1521, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_134 :
    m9t06l_00bb_odBoxOk 3
      ⟨1521, 1529, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_135 :
    m9t06l_00bb_odBoxOk 3
      ⟨1529, 1537, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_136 :
    m9t06l_00bb_odBoxOk 3
      ⟨1537, 1545, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_137 :
    m9t06l_00bb_odBoxOk 3
      ⟨1545, 1553, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_138 :
    m9t06l_00bb_odBoxOk 3
      ⟨1553, 1561, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_139 :
    m9t06l_00bb_odBoxOk 3
      ⟨1561, 1569, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_140 :
    m9t06l_00bb_odBoxOk 3
      ⟨1569, 1577, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_141 :
    m9t06l_00bb_odBoxOk 3
      ⟨1577, 1585, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_142 :
    m9t06l_00bb_odBoxOk 3
      ⟨1585, 1593, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_143 :
    m9t06l_00bb_odBoxOk 3
      ⟨1593, 1601, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_144 :
    m9t06l_00bb_odBoxOk 3
      ⟨1601, 1609, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_145 :
    m9t06l_00bb_odBoxOk 3
      ⟨1609, 1617, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_146 :
    m9t06l_00bb_odBoxOk 3
      ⟨1617, 1625, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_147 :
    m9t06l_00bb_odBoxOk 3
      ⟨1625, 1633, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_148 :
    m9t06l_00bb_odBoxOk 3
      ⟨1633, 1641, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_149 :
    m9t06l_00bb_odBoxOk 3
      ⟨1641, 1649, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_150 :
    m9t06l_00bb_odBoxOk 3
      ⟨1649, 1657, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_151 :
    m9t06l_00bb_odBoxOk 3
      ⟨1657, 1665, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_152 :
    m9t06l_00bb_odBoxOk 3
      ⟨1665, 1673, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_153 :
    m9t06l_00bb_odBoxOk 3
      ⟨1673, 1681, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_154 :
    m9t06l_00bb_odBoxOk 3
      ⟨1681, 1689, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_155 :
    m9t06l_00bb_odBoxOk 3
      ⟨1689, 1697, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_156 :
    m9t06l_00bb_odBoxOk 3
      ⟨1697, 1705, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_157 :
    m9t06l_00bb_odBoxOk 3
      ⟨1705, 1713, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_158 :
    m9t06l_00bb_odBoxOk 3
      ⟨1713, 1721, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_159 :
    m9t06l_00bb_odBoxOk 3
      ⟨1721, 1729, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_160 :
    m9t06l_00bb_odBoxOk 3
      ⟨1729, 1737, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_161 :
    m9t06l_00bb_odBoxOk 3
      ⟨1737, 1745, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_162 :
    m9t06l_00bb_odBoxOk 3
      ⟨1745, 1753, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_163 :
    m9t06l_00bb_odBoxOk 3
      ⟨1753, 1761, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_164 :
    m9t06l_00bb_odBoxOk 3
      ⟨1761, 1769, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_165 :
    m9t06l_00bb_odBoxOk 3
      ⟨1769, 1777, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_166 :
    m9t06l_00bb_odBoxOk 3
      ⟨1777, 1785, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_167 :
    m9t06l_00bb_odBoxOk 3
      ⟨1785, 1793, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_168 :
    m9t06l_00bb_odBoxOk 3
      ⟨1793, 1801, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_169 :
    m9t06l_00bb_odBoxOk 3
      ⟨1801, 1809, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_170 :
    m9t06l_00bb_odBoxOk 3
      ⟨1809, 1817, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_171 :
    m9t06l_00bb_odBoxOk 3
      ⟨1817, 1825, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_172 :
    m9t06l_00bb_odBoxOk 3
      ⟨1825, 1833, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_173 :
    m9t06l_00bb_odBoxOk 3
      ⟨1833, 1841, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_174 :
    m9t06l_00bb_odBoxOk 3
      ⟨1841, 1849, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_175 :
    m9t06l_00bb_odBoxOk 3
      ⟨1849, 1857, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_176 :
    m9t06l_00bb_odBoxOk 3
      ⟨1857, 1865, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_177 :
    m9t06l_00bb_odBoxOk 3
      ⟨1865, 1873, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_178 :
    m9t06l_00bb_odBoxOk 3
      ⟨1873, 1881, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_179 :
    m9t06l_00bb_odBoxOk 3
      ⟨1881, 1889, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_180 :
    m9t06l_00bb_odBoxOk 3
      ⟨1889, 1897, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_181 :
    m9t06l_00bb_odBoxOk 3
      ⟨1897, 1905, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_182 :
    m9t06l_00bb_odBoxOk 3
      ⟨1905, 1913, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_183 :
    m9t06l_00bb_odBoxOk 3
      ⟨1913, 1921, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_184 :
    m9t06l_00bb_odBoxOk 3
      ⟨1921, 1929, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_185 :
    m9t06l_00bb_odBoxOk 3
      ⟨1929, 1937, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_186 :
    m9t06l_00bb_odBoxOk 3
      ⟨1937, 1945, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_187 :
    m9t06l_00bb_odBoxOk 3
      ⟨1945, 1953, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_188 :
    m9t06l_00bb_odBoxOk 3
      ⟨1953, 1961, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_189 :
    m9t06l_00bb_odBoxOk 3
      ⟨1961, 1969, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_190 :
    m9t06l_00bb_odBoxOk 3
      ⟨1969, 1977, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_191 :
    m9t06l_00bb_odBoxOk 3
      ⟨1977, 1985, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_192 :
    m9t06l_00bb_odBoxOk 3
      ⟨1985, 1993, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_193 :
    m9t06l_00bb_odBoxOk 3
      ⟨1993, 2001, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_194 :
    m9t06l_00bb_odBoxOk 3
      ⟨2001, 2009, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_195 :
    m9t06l_00bb_odBoxOk 3
      ⟨2009, 2017, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_196 :
    m9t06l_00bb_odBoxOk 3
      ⟨2017, 2025, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_197 :
    m9t06l_00bb_odBoxOk 3
      ⟨2025, 2033, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_198 :
    m9t06l_00bb_odBoxOk 3
      ⟨2033, 2041, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_199 :
    m9t06l_00bb_odBoxOk 3
      ⟨2041, 2049, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_200 :
    m9t06l_00bb_odBoxOk 3
      ⟨2049, 2057, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_201 :
    m9t06l_00bb_odBoxOk 3
      ⟨2057, 2065, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_202 :
    m9t06l_00bb_odBoxOk 3
      ⟨2065, 2073, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_203 :
    m9t06l_00bb_odBoxOk 3
      ⟨2073, 2081, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_204 :
    m9t06l_00bb_odBoxOk 3
      ⟨2081, 2089, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_205 :
    m9t06l_00bb_odBoxOk 3
      ⟨2089, 2097, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_206 :
    m9t06l_00bb_odBoxOk 3
      ⟨2097, 2105, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_207 :
    m9t06l_00bb_odBoxOk 3
      ⟨2105, 2113, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_208 :
    m9t06l_00bb_odBoxOk 3
      ⟨2113, 2121, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_209 :
    m9t06l_00bb_odBoxOk 3
      ⟨2121, 2129, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_210 :
    m9t06l_00bb_odBoxOk 3
      ⟨2129, 2137, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_211 :
    m9t06l_00bb_odBoxOk 3
      ⟨2137, 2145, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_212 :
    m9t06l_00bb_odBoxOk 3
      ⟨2145, 2153, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_213 :
    m9t06l_00bb_odBoxOk 3
      ⟨2153, 2161, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_214 :
    m9t06l_00bb_odBoxOk 3
      ⟨2161, 2169, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_215 :
    m9t06l_00bb_odBoxOk 3
      ⟨2169, 2177, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_216 :
    m9t06l_00bb_odBoxOk 3
      ⟨2177, 2185, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_217 :
    m9t06l_00bb_odBoxOk 3
      ⟨2185, 2193, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_218 :
    m9t06l_00bb_odBoxOk 3
      ⟨2193, 2201, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_219 :
    m9t06l_00bb_odBoxOk 3
      ⟨2201, 2209, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_220 :
    m9t06l_00bb_odBoxOk 3
      ⟨2209, 2217, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_221 :
    m9t06l_00bb_odBoxOk 3
      ⟨2217, 2225, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_222 :
    m9t06l_00bb_odBoxOk 3
      ⟨2225, 2233, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_223 :
    m9t06l_00bb_odBoxOk 3
      ⟨2233, 2241, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_224 :
    m9t06l_00bb_odBoxOk 3
      ⟨2241, 2249, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_225 :
    m9t06l_00bb_odBoxOk 3
      ⟨2249, 2257, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_226 :
    m9t06l_00bb_odBoxOk 3
      ⟨2257, 2265, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_227 :
    m9t06l_00bb_odBoxOk 3
      ⟨2265, 2273, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_228 :
    m9t06l_00bb_odBoxOk 3
      ⟨2273, 2281, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_229 :
    m9t06l_00bb_odBoxOk 3
      ⟨2281, 2289, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_230 :
    m9t06l_00bb_odBoxOk 3
      ⟨2289, 2297, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_231 :
    m9t06l_00bb_odBoxOk 3
      ⟨2297, 2305, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_232 :
    m9t06l_00bb_odBoxOk 3
      ⟨2305, 2313, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_233 :
    m9t06l_00bb_odBoxOk 3
      ⟨2313, 2321, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_234 :
    m9t06l_00bb_odBoxOk 3
      ⟨2321, 2329, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_235 :
    m9t06l_00bb_odBoxOk 3
      ⟨2329, 2345, 256, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_236 :
    m9t06l_00bb_odBoxOk 3
      ⟨2345, 2361, 256, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_237 :
    m9t06l_00bb_odBoxOk 3
      ⟨2361, 2377, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_238 :
    m9t06l_00bb_odBoxOk 3
      ⟨2377, 2393, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_239 :
    m9t06l_00bb_odBoxOk 3
      ⟨2393, 2409, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_240 :
    m9t06l_00bb_odBoxOk 3
      ⟨2409, 2425, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_241 :
    m9t06l_00bb_odBoxOk 3
      ⟨2425, 2441, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_242 :
    m9t06l_00bb_odBoxOk 3
      ⟨2441, 2457, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_243 :
    m9t06l_00bb_odBoxOk 3
      ⟨2457, 2473, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_244 :
    m9t06l_00bb_odBoxOk 3
      ⟨2473, 2489, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_245 :
    m9t06l_00bb_odBoxOk 3
      ⟨2489, 2505, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_246 :
    m9t06l_00bb_odBoxOk 3
      ⟨2505, 2521, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_247 :
    m9t06l_00bb_odBoxOk 3
      ⟨2521, 2537, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_248 :
    m9t06l_00bb_odBoxOk 3
      ⟨2537, 2553, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_249 :
    m9t06l_00bb_odBoxOk 3
      ⟨2553, 2569, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_250 :
    m9t06l_00bb_odBoxOk 3
      ⟨2569, 2585, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_251 :
    m9t06l_00bb_odBoxOk 3
      ⟨2585, 2601, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_252 :
    m9t06l_00bb_odBoxOk 3
      ⟨2601, 2617, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_253 :
    m9t06l_00bb_odBoxOk 3
      ⟨2617, 2633, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_254 :
    m9t06l_00bb_odBoxOk 3
      ⟨2633, 2665, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_255 :
    m9t06l_00bb_odBoxOk 3
      ⟨2665, 2697, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_256 :
    m9t06l_00bb_odBoxOk 3
      ⟨2697, 2729, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_257 :
    m9t06l_00bb_odBoxOk 3
      ⟨2729, 2761, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_258 :
    m9t06l_00bb_odBoxOk 3
      ⟨2761, 2793, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_259 :
    m9t06l_00bb_odBoxOk 3
      ⟨2793, 2825, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_260 :
    m9t06l_00bb_odBoxOk 3
      ⟨2825, 2857, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_261 :
    m9t06l_00bb_odBoxOk 3
      ⟨2857, 2889, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_262 :
    m9t06l_00bb_odBoxOk 3
      ⟨2889, 2921, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_263 :
    m9t06l_00bb_odBoxOk 3
      ⟨2921, 2953, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_264 :
    m9t06l_00bb_odBoxOk 3
      ⟨2953, 2985, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_265 :
    m9t06l_00bb_odBoxOk 3
      ⟨2985, 3017, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_266 :
    m9t06l_00bb_odBoxOk 3
      ⟨3017, 3049, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_267 :
    m9t06l_00bb_odBoxOk 3
      ⟨3049, 3081, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_268 :
    m9t06l_00bb_odBoxOk 3
      ⟨3081, 3113, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_269 :
    m9t06l_00bb_odBoxOk 3
      ⟨3113, 3145, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_270 :
    m9t06l_00bb_odBoxOk 3
      ⟨3145, 3209, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_271 :
    m9t06l_00bb_odBoxOk 3
      ⟨3209, 3273, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_272 :
    m9t06l_00bb_odBoxOk 3
      ⟨3273, 3337, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_273 :
    m9t06l_00bb_odBoxOk 3
      ⟨3337, 3401, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_274 :
    m9t06l_00bb_odBoxOk 3
      ⟨3401, 3465, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_275 :
    m9t06l_00bb_odBoxOk 3
      ⟨3465, 3529, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_276 :
    m9t06l_00bb_odBoxOk 3
      ⟨3529, 3593, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_277 :
    m9t06l_00bb_odBoxOk 3
      ⟨3593, 3657, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_278 :
    m9t06l_00bb_odBoxOk 3
      ⟨3657, 3721, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_279 :
    m9t06l_00bb_odBoxOk 3
      ⟨3721, 3785, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_280 :
    m9t06l_00bb_odBoxOk 3
      ⟨3785, 3849, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_281 :
    m9t06l_00bb_odBoxOk 3
      ⟨3849, 3913, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_282 :
    m9t06l_00bb_odBoxOk 3
      ⟨3913, 3977, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_283 :
    m9t06l_00bb_odBoxOk 3
      ⟨3977, 4041, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_284 :
    m9t06l_00bb_odBoxOk 3
      ⟨4041, 4169, 256, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_285 :
    m9t06l_00bb_odBoxOk 3
      ⟨4169, 4297, 256, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_286 :
    m9t06l_00bb_odBoxOk 3
      ⟨4297, 4425, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_287 :
    m9t06l_00bb_odBoxOk 3
      ⟨4425, 4553, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_288 :
    m9t06l_00bb_odBoxOk 3
      ⟨4553, 4681, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_289 :
    m9t06l_00bb_odBoxOk 3
      ⟨4681, 4809, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_290 :
    m9t06l_00bb_odBoxOk 3
      ⟨4809, 4937, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_291 :
    m9t06l_00bb_odBoxOk 3
      ⟨4937, 5065, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_292 :
    m9t06l_00bb_odBoxOk 3
      ⟨5065, 5193, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_293 :
    m9t06l_00bb_odBoxOk 3
      ⟨5193, 5321, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_294 :
    m9t06l_00bb_odBoxOk 3
      ⟨5321, 5449, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_295 :
    m9t06l_00bb_odBoxOk 3
      ⟨5449, 5577, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_296 :
    m9t06l_00bb_odBoxOk 3
      ⟨5577, 5705, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_297 :
    m9t06l_00bb_odBoxOk 3
      ⟨5705, 5833, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_298 :
    m9t06l_00bb_odBoxOk 3
      ⟨5833, 6089, 256, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_299 :
    m9t06l_00bb_odBoxOk 3
      ⟨6089, 6345, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_300 :
    m9t06l_00bb_odBoxOk 3
      ⟨6345, 6601, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_301 :
    m9t06l_00bb_odBoxOk 3
      ⟨6601, 6857, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_302 :
    m9t06l_00bb_odBoxOk 3
      ⟨6857, 7113, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_303 :
    m9t06l_00bb_odBoxOk 3
      ⟨7113, 7369, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_304 :
    m9t06l_00bb_odBoxOk 3
      ⟨7369, 7625, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_305 :
    m9t06l_00bb_odBoxOk 3
      ⟨7625, 7881, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_306 :
    m9t06l_00bb_odBoxOk 3
      ⟨7881, 8137, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_307 :
    m9t06l_00bb_odBoxOk 3
      ⟨8137, 8393, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_308 :
    m9t06l_00bb_odBoxOk 3
      ⟨8393, 8649, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_309 :
    m9t06l_00bb_odBoxOk 3
      ⟨8649, 8905, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_310 :
    m9t06l_00bb_odBoxOk 3
      ⟨8905, 9161, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_311 :
    m9t06l_00bb_odBoxOk 3
      ⟨9161, 9673, 256, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_312 :
    m9t06l_00bb_odBoxOk 3
      ⟨9673, 10185, 256, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_313 :
    m9t06l_00bb_odBoxOk 3
      ⟨10185, 10697, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_314 :
    m9t06l_00bb_odBoxOk 3
      ⟨10697, 11209, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_315 :
    m9t06l_00bb_odBoxOk 3
      ⟨11209, 11721, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_316 :
    m9t06l_00bb_odBoxOk 3
      ⟨11721, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06l_00bb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 3
      48 1
      4753 1024 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 3
      48 1
      4 1 (m9t06l_00bb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_59 <|
  hr
private theorem m9t06l_00bb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 3
      48 1
      1409 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 3
      48 1
      4753 1024 (m9t06l_00bb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_119 <|
  hr
private theorem m9t06l_00bb_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 3
      48 1
      1889 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 3
      48 1
      1409 256 (m9t06l_00bb_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_179 <|
  hr
private theorem m9t06l_00bb_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 3
      48 1
      2409 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 3
      48 1
      1889 256 (m9t06l_00bb_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_239 <|
  hr
private theorem m9t06l_00bb_od3_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 3
      48 1
      6345 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 3
      48 1
      2409 256 (m9t06l_00bb_od3_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_299 <|
  hr
private theorem m9t06l_00bb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 3
      48 1
      6345 256 m9t06l_00bb_od3_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06l_00bb_od3_316 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06l_00bb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06l_00bb_pPos m9t06l_00bb_pNeg m9t06l_00bb_pPosCol m9t06l_00bb_pNegCol
      4135 4136 11154 11156 8000 3
      48 1
      4 1 m9t06l_00bb_od3_boxes = true :=
  m9t06l_00bb_od3_ok_s0 <|
  m9t06l_00bb_od3_ok_s1 <|
  m9t06l_00bb_od3_ok_s2 <|
  m9t06l_00bb_od3_ok_s3 <|
  m9t06l_00bb_od3_ok_s4 <|
  m9t06l_00bb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
