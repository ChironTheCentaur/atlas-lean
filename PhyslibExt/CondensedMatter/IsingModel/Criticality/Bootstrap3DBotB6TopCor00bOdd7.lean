/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6TopCor00bCore

/-!
# Mixed Odd Chunk 7 for `[0.517044,0.517088]x[1.399938,1.4]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6tc_00b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6tc_00b_od7_0 :
    b6tc_00b_odBoxOk 7
      ⟨1024, 1025, 128, 52, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_1 :
    b6tc_00b_odBoxOk 7
      ⟨1025, 1026, 128, 52, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_2 :
    b6tc_00b_odBoxOk 7
      ⟨1026, 1027, 128, 52, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_3 :
    b6tc_00b_odBoxOk 7
      ⟨1027, 1028, 128, 52, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_4 :
    b6tc_00b_odBoxOk 7
      ⟨1028, 1029, 128, 52, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_5 :
    b6tc_00b_odBoxOk 7
      ⟨1029, 1030, 128, 52, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_6 :
    b6tc_00b_odBoxOk 7
      ⟨1030, 1031, 128, 52, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_7 :
    b6tc_00b_odBoxOk 7
      ⟨1031, 1032, 128, 52, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_8 :
    b6tc_00b_odBoxOk 7
      ⟨1032, 1033, 128, 52, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_9 :
    b6tc_00b_odBoxOk 7
      ⟨1033, 1034, 128, 52, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_10 :
    b6tc_00b_odBoxOk 7
      ⟨1034, 1035, 128, 52, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_11 :
    b6tc_00b_odBoxOk 7
      ⟨1035, 1036, 128, 52, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_12 :
    b6tc_00b_odBoxOk 7
      ⟨1036, 1037, 128, 52, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_13 :
    b6tc_00b_odBoxOk 7
      ⟨1037, 1038, 128, 52, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_14 :
    b6tc_00b_odBoxOk 7
      ⟨1038, 1039, 128, 52, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_15 :
    b6tc_00b_odBoxOk 7
      ⟨1039, 1040, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_16 :
    b6tc_00b_odBoxOk 7
      ⟨1040, 1041, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_17 :
    b6tc_00b_odBoxOk 7
      ⟨1041, 1042, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_18 :
    b6tc_00b_odBoxOk 7
      ⟨1042, 1043, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_19 :
    b6tc_00b_odBoxOk 7
      ⟨1043, 1045, 128, 52, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_20 :
    b6tc_00b_odBoxOk 7
      ⟨1045, 1047, 128, 52, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_21 :
    b6tc_00b_odBoxOk 7
      ⟨1047, 1049, 128, 52, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_22 :
    b6tc_00b_odBoxOk 7
      ⟨1049, 1051, 128, 52, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_23 :
    b6tc_00b_odBoxOk 7
      ⟨1051, 1053, 128, 52, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_24 :
    b6tc_00b_odBoxOk 7
      ⟨1053, 1055, 128, 52, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_25 :
    b6tc_00b_odBoxOk 7
      ⟨1055, 1057, 128, 52, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_26 :
    b6tc_00b_odBoxOk 7
      ⟨1057, 1059, 128, 52, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_27 :
    b6tc_00b_odBoxOk 7
      ⟨1059, 1061, 128, 52, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_28 :
    b6tc_00b_odBoxOk 7
      ⟨1061, 1063, 128, 52, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_29 :
    b6tc_00b_odBoxOk 7
      ⟨1063, 1065, 128, 52, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_30 :
    b6tc_00b_odBoxOk 7
      ⟨1065, 1067, 128, 52, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_31 :
    b6tc_00b_odBoxOk 7
      ⟨1067, 1069, 128, 52, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_32 :
    b6tc_00b_odBoxOk 7
      ⟨1069, 1070, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_33 :
    b6tc_00b_odBoxOk 7
      ⟨1070, 1071, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_34 :
    b6tc_00b_odBoxOk 7
      ⟨1071, 1072, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_35 :
    b6tc_00b_odBoxOk 7
      ⟨1072, 1073, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_36 :
    b6tc_00b_odBoxOk 7
      ⟨1073, 1074, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_37 :
    b6tc_00b_odBoxOk 7
      ⟨1074, 1075, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_38 :
    b6tc_00b_odBoxOk 7
      ⟨1075, 1076, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_39 :
    b6tc_00b_odBoxOk 7
      ⟨1076, 1077, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_40 :
    b6tc_00b_odBoxOk 7
      ⟨1077, 1078, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_41 :
    b6tc_00b_odBoxOk 7
      ⟨1078, 1079, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_42 :
    b6tc_00b_odBoxOk 7
      ⟨1079, 1080, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_43 :
    b6tc_00b_odBoxOk 7
      ⟨1080, 1081, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_44 :
    b6tc_00b_odBoxOk 7
      ⟨1081, 1082, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_45 :
    b6tc_00b_odBoxOk 7
      ⟨1082, 1083, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_46 :
    b6tc_00b_odBoxOk 7
      ⟨1083, 1084, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_47 :
    b6tc_00b_odBoxOk 7
      ⟨1084, 1085, 128, 52, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_48 :
    b6tc_00b_odBoxOk 7
      ⟨1085, 1086, 128, 52, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_49 :
    b6tc_00b_odBoxOk 7
      ⟨1086, 1087, 128, 52, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_50 :
    b6tc_00b_odBoxOk 7
      ⟨1087, 1088, 128, 52, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_51 :
    b6tc_00b_odBoxOk 7
      ⟨1088, 1089, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_52 :
    b6tc_00b_odBoxOk 7
      ⟨1089, 1090, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_53 :
    b6tc_00b_odBoxOk 7
      ⟨1090, 1091, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_54 :
    b6tc_00b_odBoxOk 7
      ⟨1091, 1092, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_55 :
    b6tc_00b_odBoxOk 7
      ⟨1092, 1093, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_56 :
    b6tc_00b_odBoxOk 7
      ⟨1093, 1094, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_57 :
    b6tc_00b_odBoxOk 7
      ⟨1094, 1095, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_58 :
    b6tc_00b_odBoxOk 7
      ⟨1095, 1096, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_59 :
    b6tc_00b_odBoxOk 7
      ⟨1096, 1097, 128, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_60 :
    b6tc_00b_odBoxOk 7
      ⟨1097, 1098, 128, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_61 :
    b6tc_00b_odBoxOk 7
      ⟨1098, 1099, 128, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_62 :
    b6tc_00b_odBoxOk 7
      ⟨1099, 1100, 128, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_63 :
    b6tc_00b_odBoxOk 7
      ⟨1100, 1101, 128, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_64 :
    b6tc_00b_odBoxOk 7
      ⟨1101, 1102, 128, 52, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_65 :
    b6tc_00b_odBoxOk 7
      ⟨1102, 1103, 128, 52, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_66 :
    b6tc_00b_odBoxOk 7
      ⟨1103, 1104, 128, 52, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_67 :
    b6tc_00b_odBoxOk 7
      ⟨1104, 1105, 128, 52, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_68 :
    b6tc_00b_odBoxOk 7
      ⟨2210, 2211, 256, 58, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_69 :
    b6tc_00b_odBoxOk 7
      ⟨2211, 2212, 256, 58, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_70 :
    b6tc_00b_odBoxOk 7
      ⟨2212, 2213, 256, 58, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_71 :
    b6tc_00b_odBoxOk 7
      ⟨2213, 2214, 256, 58, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_72 :
    b6tc_00b_odBoxOk 7
      ⟨2214, 2215, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_73 :
    b6tc_00b_odBoxOk 7
      ⟨2215, 2216, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_74 :
    b6tc_00b_odBoxOk 7
      ⟨2216, 2217, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_75 :
    b6tc_00b_odBoxOk 7
      ⟨2217, 2218, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_76 :
    b6tc_00b_odBoxOk 7
      ⟨2218, 2219, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_77 :
    b6tc_00b_odBoxOk 7
      ⟨2219, 2220, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_78 :
    b6tc_00b_odBoxOk 7
      ⟨2220, 2221, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_79 :
    b6tc_00b_odBoxOk 7
      ⟨2221, 2222, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_80 :
    b6tc_00b_odBoxOk 7
      ⟨2222, 2223, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_81 :
    b6tc_00b_odBoxOk 7
      ⟨2223, 2224, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_82 :
    b6tc_00b_odBoxOk 7
      ⟨2224, 2225, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_83 :
    b6tc_00b_odBoxOk 7
      ⟨2225, 2226, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_84 :
    b6tc_00b_odBoxOk 7
      ⟨2226, 2227, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_85 :
    b6tc_00b_odBoxOk 7
      ⟨2227, 2228, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_86 :
    b6tc_00b_odBoxOk 7
      ⟨2228, 2229, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_87 :
    b6tc_00b_odBoxOk 7
      ⟨2229, 2230, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_88 :
    b6tc_00b_odBoxOk 7
      ⟨2230, 2231, 256, 58, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_89 :
    b6tc_00b_odBoxOk 7
      ⟨2231, 2232, 256, 58, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_90 :
    b6tc_00b_odBoxOk 7
      ⟨2232, 2233, 256, 58, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_91 :
    b6tc_00b_odBoxOk 7
      ⟨2233, 2234, 256, 58, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_92 :
    b6tc_00b_odBoxOk 7
      ⟨2234, 2235, 256, 58, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_93 :
    b6tc_00b_odBoxOk 7
      ⟨2235, 2236, 256, 58, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_94 :
    b6tc_00b_odBoxOk 7
      ⟨2236, 2237, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_95 :
    b6tc_00b_odBoxOk 7
      ⟨2237, 2238, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_96 :
    b6tc_00b_odBoxOk 7
      ⟨2238, 2239, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_97 :
    b6tc_00b_odBoxOk 7
      ⟨2239, 2240, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_98 :
    b6tc_00b_odBoxOk 7
      ⟨2240, 2241, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_99 :
    b6tc_00b_odBoxOk 7
      ⟨2241, 2242, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_100 :
    b6tc_00b_odBoxOk 7
      ⟨2242, 2243, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_101 :
    b6tc_00b_odBoxOk 7
      ⟨2243, 2244, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_102 :
    b6tc_00b_odBoxOk 7
      ⟨2244, 2245, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_103 :
    b6tc_00b_odBoxOk 7
      ⟨2245, 2246, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_104 :
    b6tc_00b_odBoxOk 7
      ⟨2246, 2247, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_105 :
    b6tc_00b_odBoxOk 7
      ⟨2247, 2248, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_106 :
    b6tc_00b_odBoxOk 7
      ⟨2248, 2249, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_107 :
    b6tc_00b_odBoxOk 7
      ⟨2249, 2250, 256, 58, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_108 :
    b6tc_00b_odBoxOk 7
      ⟨2250, 2251, 256, 58, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_109 :
    b6tc_00b_odBoxOk 7
      ⟨2251, 2252, 256, 58, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_110 :
    b6tc_00b_odBoxOk 7
      ⟨2252, 2253, 256, 58, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_111 :
    b6tc_00b_odBoxOk 7
      ⟨2253, 2254, 256, 58, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_112 :
    b6tc_00b_odBoxOk 7
      ⟨2254, 2255, 256, 58, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_113 :
    b6tc_00b_odBoxOk 7
      ⟨2255, 2256, 256, 58, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_114 :
    b6tc_00b_odBoxOk 7
      ⟨1128, 1129, 128, 52, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_115 :
    b6tc_00b_odBoxOk 7
      ⟨1129, 1130, 128, 52, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_116 :
    b6tc_00b_odBoxOk 7
      ⟨1130, 1131, 128, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_117 :
    b6tc_00b_odBoxOk 7
      ⟨1131, 1132, 128, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_118 :
    b6tc_00b_odBoxOk 7
      ⟨1132, 1133, 128, 52, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_119 :
    b6tc_00b_odBoxOk 7
      ⟨1133, 1134, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_120 :
    b6tc_00b_odBoxOk 7
      ⟨1134, 1135, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_121 :
    b6tc_00b_odBoxOk 7
      ⟨1135, 1136, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_122 :
    b6tc_00b_odBoxOk 7
      ⟨1136, 1137, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_123 :
    b6tc_00b_odBoxOk 7
      ⟨1137, 1138, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_124 :
    b6tc_00b_odBoxOk 7
      ⟨1138, 1139, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_125 :
    b6tc_00b_odBoxOk 7
      ⟨1139, 1140, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_126 :
    b6tc_00b_odBoxOk 7
      ⟨1140, 1141, 128, 52, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_127 :
    b6tc_00b_odBoxOk 7
      ⟨1141, 1142, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_128 :
    b6tc_00b_odBoxOk 7
      ⟨1142, 1143, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_129 :
    b6tc_00b_odBoxOk 7
      ⟨1143, 1144, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_130 :
    b6tc_00b_odBoxOk 7
      ⟨1144, 1145, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_131 :
    b6tc_00b_odBoxOk 7
      ⟨1145, 1146, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_132 :
    b6tc_00b_odBoxOk 7
      ⟨1146, 1147, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_133 :
    b6tc_00b_odBoxOk 7
      ⟨1147, 1148, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_134 :
    b6tc_00b_odBoxOk 7
      ⟨1148, 1149, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_135 :
    b6tc_00b_odBoxOk 7
      ⟨1149, 1150, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_136 :
    b6tc_00b_odBoxOk 7
      ⟨1150, 1151, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_137 :
    b6tc_00b_odBoxOk 7
      ⟨1151, 1152, 128, 52, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_138 :
    b6tc_00b_odBoxOk 7
      ⟨1152, 1153, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_139 :
    b6tc_00b_odBoxOk 7
      ⟨1153, 1155, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_140 :
    b6tc_00b_odBoxOk 7
      ⟨1155, 1157, 128, 51, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_141 :
    b6tc_00b_odBoxOk 7
      ⟨1157, 1159, 128, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_142 :
    b6tc_00b_odBoxOk 7
      ⟨1159, 1161, 128, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_143 :
    b6tc_00b_odBoxOk 7
      ⟨1161, 1163, 128, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_144 :
    b6tc_00b_odBoxOk 7
      ⟨1163, 1165, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_145 :
    b6tc_00b_odBoxOk 7
      ⟨1165, 1167, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_146 :
    b6tc_00b_odBoxOk 7
      ⟨1167, 1169, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_147 :
    b6tc_00b_odBoxOk 7
      ⟨1169, 1171, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_148 :
    b6tc_00b_odBoxOk 7
      ⟨1171, 1173, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_149 :
    b6tc_00b_odBoxOk 7
      ⟨1173, 1175, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_150 :
    b6tc_00b_odBoxOk 7
      ⟨1175, 1177, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_151 :
    b6tc_00b_odBoxOk 7
      ⟨1177, 1179, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_152 :
    b6tc_00b_odBoxOk 7
      ⟨1179, 1181, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_153 :
    b6tc_00b_odBoxOk 7
      ⟨1181, 1183, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_154 :
    b6tc_00b_odBoxOk 7
      ⟨1183, 1185, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_155 :
    b6tc_00b_odBoxOk 7
      ⟨1185, 1187, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_156 :
    b6tc_00b_odBoxOk 7
      ⟨1187, 1189, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_157 :
    b6tc_00b_odBoxOk 7
      ⟨1189, 1191, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_158 :
    b6tc_00b_odBoxOk 7
      ⟨1191, 1193, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_159 :
    b6tc_00b_odBoxOk 7
      ⟨1193, 1195, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_160 :
    b6tc_00b_odBoxOk 7
      ⟨1195, 1197, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_161 :
    b6tc_00b_odBoxOk 7
      ⟨1197, 1199, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_162 :
    b6tc_00b_odBoxOk 7
      ⟨1199, 1201, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_163 :
    b6tc_00b_odBoxOk 7
      ⟨1201, 1203, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_164 :
    b6tc_00b_odBoxOk 7
      ⟨1203, 1205, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_165 :
    b6tc_00b_odBoxOk 7
      ⟨1205, 1207, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_166 :
    b6tc_00b_odBoxOk 7
      ⟨1207, 1209, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_167 :
    b6tc_00b_odBoxOk 7
      ⟨1209, 1211, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_168 :
    b6tc_00b_odBoxOk 7
      ⟨1211, 1213, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_169 :
    b6tc_00b_odBoxOk 7
      ⟨1213, 1215, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_170 :
    b6tc_00b_odBoxOk 7
      ⟨1215, 1217, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_171 :
    b6tc_00b_odBoxOk 7
      ⟨1217, 1219, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_172 :
    b6tc_00b_odBoxOk 7
      ⟨1219, 1221, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_173 :
    b6tc_00b_odBoxOk 7
      ⟨1221, 1223, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_174 :
    b6tc_00b_odBoxOk 7
      ⟨1223, 1227, 128, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_175 :
    b6tc_00b_odBoxOk 7
      ⟨1227, 1231, 128, 51, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_176 :
    b6tc_00b_odBoxOk 7
      ⟨1231, 1235, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_177 :
    b6tc_00b_odBoxOk 7
      ⟨1235, 1239, 128, 51, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_178 :
    b6tc_00b_odBoxOk 7
      ⟨1239, 1243, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_179 :
    b6tc_00b_odBoxOk 7
      ⟨1243, 1247, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_180 :
    b6tc_00b_odBoxOk 7
      ⟨1247, 1251, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_181 :
    b6tc_00b_odBoxOk 7
      ⟨1251, 1255, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_182 :
    b6tc_00b_odBoxOk 7
      ⟨1255, 1259, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_183 :
    b6tc_00b_odBoxOk 7
      ⟨1259, 1263, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_184 :
    b6tc_00b_odBoxOk 7
      ⟨1263, 1267, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_185 :
    b6tc_00b_odBoxOk 7
      ⟨1267, 1271, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_186 :
    b6tc_00b_odBoxOk 7
      ⟨1271, 1275, 128, 51, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_187 :
    b6tc_00b_odBoxOk 7
      ⟨1275, 1279, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_188 :
    b6tc_00b_odBoxOk 7
      ⟨1279, 1283, 128, 51, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_189 :
    b6tc_00b_odBoxOk 7
      ⟨1283, 1287, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_190 :
    b6tc_00b_odBoxOk 7
      ⟨1287, 1291, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_191 :
    b6tc_00b_odBoxOk 7
      ⟨1291, 1295, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_192 :
    b6tc_00b_odBoxOk 7
      ⟨1295, 1299, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_193 :
    b6tc_00b_odBoxOk 7
      ⟨1299, 1303, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_194 :
    b6tc_00b_odBoxOk 7
      ⟨1303, 1307, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_195 :
    b6tc_00b_odBoxOk 7
      ⟨1307, 1311, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_196 :
    b6tc_00b_odBoxOk 7
      ⟨1311, 1315, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_197 :
    b6tc_00b_odBoxOk 7
      ⟨1315, 1319, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_198 :
    b6tc_00b_odBoxOk 7
      ⟨1319, 1323, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_199 :
    b6tc_00b_odBoxOk 7
      ⟨1323, 1327, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_200 :
    b6tc_00b_odBoxOk 7
      ⟨1327, 1331, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_201 :
    b6tc_00b_odBoxOk 7
      ⟨1331, 1335, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_202 :
    b6tc_00b_odBoxOk 7
      ⟨1335, 1339, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_203 :
    b6tc_00b_odBoxOk 7
      ⟨1339, 1343, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_204 :
    b6tc_00b_odBoxOk 7
      ⟨1343, 1347, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_205 :
    b6tc_00b_odBoxOk 7
      ⟨1347, 1351, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_206 :
    b6tc_00b_odBoxOk 7
      ⟨1351, 1355, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_207 :
    b6tc_00b_odBoxOk 7
      ⟨1355, 1359, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_208 :
    b6tc_00b_odBoxOk 7
      ⟨1359, 1363, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_209 :
    b6tc_00b_odBoxOk 7
      ⟨1363, 1367, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_210 :
    b6tc_00b_odBoxOk 7
      ⟨1367, 1371, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_211 :
    b6tc_00b_odBoxOk 7
      ⟨1371, 1375, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_212 :
    b6tc_00b_odBoxOk 7
      ⟨1375, 1379, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_213 :
    b6tc_00b_odBoxOk 7
      ⟨1379, 1383, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_214 :
    b6tc_00b_odBoxOk 7
      ⟨1383, 1387, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_215 :
    b6tc_00b_odBoxOk 7
      ⟨1387, 1391, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_216 :
    b6tc_00b_odBoxOk 7
      ⟨1391, 1395, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_217 :
    b6tc_00b_odBoxOk 7
      ⟨1395, 1399, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_218 :
    b6tc_00b_odBoxOk 7
      ⟨1399, 1403, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_219 :
    b6tc_00b_odBoxOk 7
      ⟨1403, 1407, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_220 :
    b6tc_00b_odBoxOk 7
      ⟨1407, 1411, 128, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_221 :
    b6tc_00b_odBoxOk 7
      ⟨1411, 1415, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_222 :
    b6tc_00b_odBoxOk 7
      ⟨1415, 1419, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_223 :
    b6tc_00b_odBoxOk 7
      ⟨1419, 1423, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_224 :
    b6tc_00b_odBoxOk 7
      ⟨1423, 1427, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_225 :
    b6tc_00b_odBoxOk 7
      ⟨1427, 1431, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_226 :
    b6tc_00b_odBoxOk 7
      ⟨1431, 1435, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_227 :
    b6tc_00b_odBoxOk 7
      ⟨1435, 1439, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_228 :
    b6tc_00b_odBoxOk 7
      ⟨1439, 1443, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_229 :
    b6tc_00b_odBoxOk 7
      ⟨1443, 1447, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_230 :
    b6tc_00b_odBoxOk 7
      ⟨1447, 1451, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_231 :
    b6tc_00b_odBoxOk 7
      ⟨1451, 1455, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_232 :
    b6tc_00b_odBoxOk 7
      ⟨1455, 1459, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_233 :
    b6tc_00b_odBoxOk 7
      ⟨1459, 1463, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_234 :
    b6tc_00b_odBoxOk 7
      ⟨1463, 1467, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_235 :
    b6tc_00b_odBoxOk 7
      ⟨1467, 1471, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_236 :
    b6tc_00b_odBoxOk 7
      ⟨1471, 1475, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_237 :
    b6tc_00b_odBoxOk 7
      ⟨1475, 1479, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_238 :
    b6tc_00b_odBoxOk 7
      ⟨1479, 1483, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_239 :
    b6tc_00b_odBoxOk 7
      ⟨1483, 1487, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_240 :
    b6tc_00b_odBoxOk 7
      ⟨1487, 1491, 128, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_241 :
    b6tc_00b_odBoxOk 7
      ⟨1491, 1495, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_242 :
    b6tc_00b_odBoxOk 7
      ⟨1495, 1499, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_243 :
    b6tc_00b_odBoxOk 7
      ⟨1499, 1503, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_244 :
    b6tc_00b_odBoxOk 7
      ⟨1503, 1507, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_245 :
    b6tc_00b_odBoxOk 7
      ⟨1507, 1511, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_246 :
    b6tc_00b_odBoxOk 7
      ⟨1511, 1515, 128, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_247 :
    b6tc_00b_odBoxOk 7
      ⟨1515, 1519, 128, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_248 :
    b6tc_00b_odBoxOk 7
      ⟨1519, 1521, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_249 :
    b6tc_00b_odBoxOk 7
      ⟨1521, 1523, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_250 :
    b6tc_00b_odBoxOk 7
      ⟨1523, 1525, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_251 :
    b6tc_00b_odBoxOk 7
      ⟨1525, 1527, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_252 :
    b6tc_00b_odBoxOk 7
      ⟨1527, 1529, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_253 :
    b6tc_00b_odBoxOk 7
      ⟨1529, 1531, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_254 :
    b6tc_00b_odBoxOk 7
      ⟨1531, 1533, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_255 :
    b6tc_00b_odBoxOk 7
      ⟨1533, 1535, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_256 :
    b6tc_00b_odBoxOk 7
      ⟨1535, 1537, 128, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_257 :
    b6tc_00b_odBoxOk 7
      ⟨1537, 1539, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_258 :
    b6tc_00b_odBoxOk 7
      ⟨1539, 1541, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_259 :
    b6tc_00b_odBoxOk 7
      ⟨1541, 1543, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_260 :
    b6tc_00b_odBoxOk 7
      ⟨1543, 1545, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_261 :
    b6tc_00b_odBoxOk 7
      ⟨1545, 1547, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_262 :
    b6tc_00b_odBoxOk 7
      ⟨1547, 1549, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_263 :
    b6tc_00b_odBoxOk 7
      ⟨1549, 1551, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_264 :
    b6tc_00b_odBoxOk 7
      ⟨1551, 1553, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_265 :
    b6tc_00b_odBoxOk 7
      ⟨1553, 1555, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_266 :
    b6tc_00b_odBoxOk 7
      ⟨1555, 1557, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_267 :
    b6tc_00b_odBoxOk 7
      ⟨1557, 1559, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_268 :
    b6tc_00b_odBoxOk 7
      ⟨1559, 1561, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_269 :
    b6tc_00b_odBoxOk 7
      ⟨1561, 1563, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_270 :
    b6tc_00b_odBoxOk 7
      ⟨1563, 1565, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_271 :
    b6tc_00b_odBoxOk 7
      ⟨1565, 1567, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_272 :
    b6tc_00b_odBoxOk 7
      ⟨1567, 1569, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_273 :
    b6tc_00b_odBoxOk 7
      ⟨1569, 1571, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_274 :
    b6tc_00b_odBoxOk 7
      ⟨1571, 1573, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_275 :
    b6tc_00b_odBoxOk 7
      ⟨1573, 1575, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_276 :
    b6tc_00b_odBoxOk 7
      ⟨1575, 1577, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_277 :
    b6tc_00b_odBoxOk 7
      ⟨1577, 1579, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_278 :
    b6tc_00b_odBoxOk 7
      ⟨1579, 1581, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_279 :
    b6tc_00b_odBoxOk 7
      ⟨1581, 1583, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_280 :
    b6tc_00b_odBoxOk 7
      ⟨1583, 1585, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_281 :
    b6tc_00b_odBoxOk 7
      ⟨1585, 1587, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_282 :
    b6tc_00b_odBoxOk 7
      ⟨1587, 1589, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_283 :
    b6tc_00b_odBoxOk 7
      ⟨1589, 1591, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_284 :
    b6tc_00b_odBoxOk 7
      ⟨1591, 1593, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_285 :
    b6tc_00b_odBoxOk 7
      ⟨1593, 1595, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_286 :
    b6tc_00b_odBoxOk 7
      ⟨1595, 1597, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_287 :
    b6tc_00b_odBoxOk 7
      ⟨1597, 1599, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_288 :
    b6tc_00b_odBoxOk 7
      ⟨1599, 1601, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_289 :
    b6tc_00b_odBoxOk 7
      ⟨1601, 1603, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_290 :
    b6tc_00b_odBoxOk 7
      ⟨1603, 1605, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_291 :
    b6tc_00b_odBoxOk 7
      ⟨1605, 1607, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_292 :
    b6tc_00b_odBoxOk 7
      ⟨1607, 1609, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_293 :
    b6tc_00b_odBoxOk 7
      ⟨1609, 1611, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_294 :
    b6tc_00b_odBoxOk 7
      ⟨1611, 1613, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_295 :
    b6tc_00b_odBoxOk 7
      ⟨1613, 1615, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_296 :
    b6tc_00b_odBoxOk 7
      ⟨1615, 1617, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_297 :
    b6tc_00b_odBoxOk 7
      ⟨1617, 1619, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_298 :
    b6tc_00b_odBoxOk 7
      ⟨1619, 1621, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_299 :
    b6tc_00b_odBoxOk 7
      ⟨1621, 1623, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_300 :
    b6tc_00b_odBoxOk 7
      ⟨1623, 1625, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_301 :
    b6tc_00b_odBoxOk 7
      ⟨1625, 1627, 128, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_302 :
    b6tc_00b_odBoxOk 7
      ⟨1627, 1629, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_303 :
    b6tc_00b_odBoxOk 7
      ⟨1629, 1631, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_304 :
    b6tc_00b_odBoxOk 7
      ⟨1631, 1633, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_305 :
    b6tc_00b_odBoxOk 7
      ⟨1633, 1635, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_306 :
    b6tc_00b_odBoxOk 7
      ⟨1635, 1637, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_307 :
    b6tc_00b_odBoxOk 7
      ⟨1637, 1639, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_308 :
    b6tc_00b_odBoxOk 7
      ⟨1639, 1641, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_309 :
    b6tc_00b_odBoxOk 7
      ⟨1641, 1643, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_310 :
    b6tc_00b_odBoxOk 7
      ⟨1643, 1645, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_311 :
    b6tc_00b_odBoxOk 7
      ⟨1645, 1647, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_312 :
    b6tc_00b_odBoxOk 7
      ⟨1647, 1649, 128, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_313 :
    b6tc_00b_odBoxOk 7
      ⟨1649, 1651, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_314 :
    b6tc_00b_odBoxOk 7
      ⟨1651, 1653, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_315 :
    b6tc_00b_odBoxOk 7
      ⟨1653, 1655, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_316 :
    b6tc_00b_odBoxOk 7
      ⟨1655, 1657, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_317 :
    b6tc_00b_odBoxOk 7
      ⟨1657, 1659, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_318 :
    b6tc_00b_odBoxOk 7
      ⟨1659, 1661, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_319 :
    b6tc_00b_odBoxOk 7
      ⟨1661, 1663, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_320 :
    b6tc_00b_odBoxOk 7
      ⟨1663, 1665, 128, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_321 :
    b6tc_00b_odBoxOk 7
      ⟨1665, 1669, 128, 47, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_322 :
    b6tc_00b_odBoxOk 7
      ⟨1669, 1673, 128, 47, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_323 :
    b6tc_00b_odBoxOk 7
      ⟨1673, 1677, 128, 47, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_324 :
    b6tc_00b_odBoxOk 7
      ⟨1677, 1681, 128, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_325 :
    b6tc_00b_odBoxOk 7
      ⟨1681, 1685, 128, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_326 :
    b6tc_00b_odBoxOk 7
      ⟨1685, 1689, 128, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_327 :
    b6tc_00b_odBoxOk 7
      ⟨1689, 1693, 128, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_328 :
    b6tc_00b_odBoxOk 7
      ⟨1693, 1697, 128, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_329 :
    b6tc_00b_odBoxOk 7
      ⟨1697, 1701, 128, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_330 :
    b6tc_00b_odBoxOk 7
      ⟨1701, 1705, 128, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_331 :
    b6tc_00b_odBoxOk 7
      ⟨1705, 1709, 128, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_332 :
    b6tc_00b_odBoxOk 7
      ⟨1709, 1713, 128, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_333 :
    b6tc_00b_odBoxOk 7
      ⟨1713, 1717, 128, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_334 :
    b6tc_00b_odBoxOk 7
      ⟨1717, 1721, 128, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_335 :
    b6tc_00b_odBoxOk 7
      ⟨1721, 1725, 128, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_336 :
    b6tc_00b_odBoxOk 7
      ⟨1725, 1729, 128, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_337 :
    b6tc_00b_odBoxOk 7
      ⟨1729, 1733, 128, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_338 :
    b6tc_00b_odBoxOk 7
      ⟨1733, 1737, 128, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_339 :
    b6tc_00b_odBoxOk 7
      ⟨1737, 1741, 128, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_340 :
    b6tc_00b_odBoxOk 7
      ⟨1741, 1745, 128, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_341 :
    b6tc_00b_odBoxOk 7
      ⟨1745, 1749, 128, 47, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_342 :
    b6tc_00b_odBoxOk 7
      ⟨1749, 1753, 128, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_343 :
    b6tc_00b_odBoxOk 7
      ⟨1753, 1757, 128, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_344 :
    b6tc_00b_odBoxOk 7
      ⟨1757, 1761, 128, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_345 :
    b6tc_00b_odBoxOk 7
      ⟨1761, 1765, 128, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_346 :
    b6tc_00b_odBoxOk 7
      ⟨1765, 1769, 128, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_347 :
    b6tc_00b_odBoxOk 7
      ⟨1769, 1773, 128, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_348 :
    b6tc_00b_odBoxOk 7
      ⟨1773, 1777, 128, 47, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_349 :
    b6tc_00b_odBoxOk 7
      ⟨1777, 1785, 128, 47, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_350 :
    b6tc_00b_odBoxOk 7
      ⟨1785, 1793, 128, 47, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_351 :
    b6tc_00b_odBoxOk 7
      ⟨1793, 1801, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_352 :
    b6tc_00b_odBoxOk 7
      ⟨1801, 1809, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_353 :
    b6tc_00b_odBoxOk 7
      ⟨1809, 1817, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_354 :
    b6tc_00b_odBoxOk 7
      ⟨1817, 1825, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_355 :
    b6tc_00b_odBoxOk 7
      ⟨1825, 1833, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_356 :
    b6tc_00b_odBoxOk 7
      ⟨1833, 1841, 128, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_357 :
    b6tc_00b_odBoxOk 7
      ⟨1841, 1849, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_358 :
    b6tc_00b_odBoxOk 7
      ⟨1849, 1857, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_359 :
    b6tc_00b_odBoxOk 7
      ⟨1857, 1865, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_360 :
    b6tc_00b_odBoxOk 7
      ⟨1865, 1873, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_361 :
    b6tc_00b_odBoxOk 7
      ⟨1873, 1881, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_362 :
    b6tc_00b_odBoxOk 7
      ⟨1881, 1889, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_363 :
    b6tc_00b_odBoxOk 7
      ⟨1889, 1897, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_364 :
    b6tc_00b_odBoxOk 7
      ⟨1897, 1905, 128, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_365 :
    b6tc_00b_odBoxOk 7
      ⟨1905, 1913, 128, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_366 :
    b6tc_00b_odBoxOk 7
      ⟨1913, 1921, 128, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_367 :
    b6tc_00b_odBoxOk 7
      ⟨1921, 1929, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_368 :
    b6tc_00b_odBoxOk 7
      ⟨1929, 1937, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_369 :
    b6tc_00b_odBoxOk 7
      ⟨1937, 1945, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_370 :
    b6tc_00b_odBoxOk 7
      ⟨1945, 1953, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_371 :
    b6tc_00b_odBoxOk 7
      ⟨1953, 1961, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_372 :
    b6tc_00b_odBoxOk 7
      ⟨1961, 1969, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_373 :
    b6tc_00b_odBoxOk 7
      ⟨1969, 1977, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_374 :
    b6tc_00b_odBoxOk 7
      ⟨1977, 1985, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_375 :
    b6tc_00b_odBoxOk 7
      ⟨1985, 1993, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_376 :
    b6tc_00b_odBoxOk 7
      ⟨1993, 2001, 128, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_377 :
    b6tc_00b_odBoxOk 7
      ⟨2001, 2017, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_378 :
    b6tc_00b_odBoxOk 7
      ⟨2017, 2033, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_379 :
    b6tc_00b_odBoxOk 7
      ⟨2033, 2049, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_380 :
    b6tc_00b_odBoxOk 7
      ⟨2049, 2065, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_381 :
    b6tc_00b_odBoxOk 7
      ⟨2065, 2081, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_382 :
    b6tc_00b_odBoxOk 7
      ⟨2081, 2097, 128, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_383 :
    b6tc_00b_odBoxOk 7
      ⟨2097, 2113, 128, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_384 :
    b6tc_00b_odBoxOk 7
      ⟨2113, 2129, 128, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_385 :
    b6tc_00b_odBoxOk 7
      ⟨2129, 2145, 128, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_386 :
    b6tc_00b_odBoxOk 7
      ⟨2145, 2161, 128, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_387 :
    b6tc_00b_odBoxOk 7
      ⟨2161, 2177, 128, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_388 :
    b6tc_00b_odBoxOk 7
      ⟨2177, 2193, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_389 :
    b6tc_00b_odBoxOk 7
      ⟨2193, 2209, 128, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_390 :
    b6tc_00b_odBoxOk 7
      ⟨2209, 2225, 128, 43, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_391 :
    b6tc_00b_odBoxOk 7
      ⟨2225, 2241, 128, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_392 :
    b6tc_00b_odBoxOk 7
      ⟨2241, 2257, 128, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_393 :
    b6tc_00b_odBoxOk 7
      ⟨2257, 2273, 128, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_394 :
    b6tc_00b_odBoxOk 7
      ⟨2273, 2289, 128, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_395 :
    b6tc_00b_odBoxOk 7
      ⟨2289, 2305, 128, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_396 :
    b6tc_00b_odBoxOk 7
      ⟨2305, 2321, 128, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_397 :
    b6tc_00b_odBoxOk 7
      ⟨2321, 2337, 128, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_398 :
    b6tc_00b_odBoxOk 7
      ⟨2337, 2353, 128, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_399 :
    b6tc_00b_odBoxOk 7
      ⟨2353, 2369, 128, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_400 :
    b6tc_00b_odBoxOk 7
      ⟨2369, 2385, 128, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_401 :
    b6tc_00b_odBoxOk 7
      ⟨2385, 2401, 128, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_402 :
    b6tc_00b_odBoxOk 7
      ⟨2401, 2417, 128, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_403 :
    b6tc_00b_odBoxOk 7
      ⟨2417, 2433, 128, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_404 :
    b6tc_00b_odBoxOk 7
      ⟨2433, 2449, 128, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_405 :
    b6tc_00b_odBoxOk 7
      ⟨2449, 2465, 128, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_406 :
    b6tc_00b_odBoxOk 7
      ⟨2465, 2497, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_407 :
    b6tc_00b_odBoxOk 7
      ⟨2497, 2529, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_408 :
    b6tc_00b_odBoxOk 7
      ⟨2529, 2561, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_409 :
    b6tc_00b_odBoxOk 7
      ⟨2561, 2593, 128, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_410 :
    b6tc_00b_odBoxOk 7
      ⟨2593, 2625, 128, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_411 :
    b6tc_00b_odBoxOk 7
      ⟨2625, 2657, 128, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_412 :
    b6tc_00b_odBoxOk 7
      ⟨2657, 2689, 128, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_413 :
    b6tc_00b_odBoxOk 7
      ⟨2689, 2721, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_414 :
    b6tc_00b_odBoxOk 7
      ⟨2721, 2753, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_415 :
    b6tc_00b_odBoxOk 7
      ⟨2753, 2785, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_416 :
    b6tc_00b_odBoxOk 7
      ⟨2785, 2817, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_417 :
    b6tc_00b_odBoxOk 7
      ⟨2817, 2849, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_418 :
    b6tc_00b_odBoxOk 7
      ⟨2849, 2881, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_419 :
    b6tc_00b_odBoxOk 7
      ⟨2881, 2913, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_420 :
    b6tc_00b_odBoxOk 7
      ⟨2913, 2945, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_421 :
    b6tc_00b_odBoxOk 7
      ⟨2945, 2977, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_422 :
    b6tc_00b_odBoxOk 7
      ⟨2977, 3009, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_423 :
    b6tc_00b_odBoxOk 7
      ⟨3009, 3041, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_424 :
    b6tc_00b_odBoxOk 7
      ⟨3041, 3073, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_425 :
    b6tc_00b_odBoxOk 7
      ⟨3073, 3105, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_426 :
    b6tc_00b_odBoxOk 7
      ⟨3105, 3137, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_427 :
    b6tc_00b_odBoxOk 7
      ⟨3137, 3169, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_428 :
    b6tc_00b_odBoxOk 7
      ⟨3169, 3201, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_429 :
    b6tc_00b_odBoxOk 7
      ⟨3201, 3233, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_430 :
    b6tc_00b_odBoxOk 7
      ⟨3233, 3265, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_431 :
    b6tc_00b_odBoxOk 7
      ⟨3265, 3297, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_432 :
    b6tc_00b_odBoxOk 7
      ⟨3297, 3329, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_433 :
    b6tc_00b_odBoxOk 7
      ⟨3329, 3361, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_434 :
    b6tc_00b_odBoxOk 7
      ⟨3361, 3425, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_435 :
    b6tc_00b_odBoxOk 7
      ⟨3425, 3489, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_436 :
    b6tc_00b_odBoxOk 7
      ⟨3489, 3553, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_437 :
    b6tc_00b_odBoxOk 7
      ⟨3553, 3617, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_438 :
    b6tc_00b_odBoxOk 7
      ⟨3617, 3681, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_439 :
    b6tc_00b_odBoxOk 7
      ⟨3681, 3745, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_440 :
    b6tc_00b_odBoxOk 7
      ⟨3745, 3809, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_441 :
    b6tc_00b_odBoxOk 7
      ⟨3809, 3873, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_442 :
    b6tc_00b_odBoxOk 7
      ⟨3873, 3937, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_443 :
    b6tc_00b_odBoxOk 7
      ⟨3937, 4001, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_444 :
    b6tc_00b_odBoxOk 7
      ⟨4001, 4065, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_445 :
    b6tc_00b_odBoxOk 7
      ⟨4065, 4129, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_446 :
    b6tc_00b_odBoxOk 7
      ⟨4129, 4193, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_447 :
    b6tc_00b_odBoxOk 7
      ⟨4193, 4257, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_448 :
    b6tc_00b_odBoxOk 7
      ⟨4257, 4321, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_449 :
    b6tc_00b_odBoxOk 7
      ⟨4321, 4385, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_450 :
    b6tc_00b_odBoxOk 7
      ⟨4385, 4449, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_451 :
    b6tc_00b_odBoxOk 7
      ⟨4449, 4513, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_452 :
    b6tc_00b_odBoxOk 7
      ⟨4513, 4577, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_453 :
    b6tc_00b_odBoxOk 7
      ⟨4577, 4641, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_454 :
    b6tc_00b_odBoxOk 7
      ⟨4641, 4705, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_455 :
    b6tc_00b_odBoxOk 7
      ⟨4705, 4769, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_456 :
    b6tc_00b_odBoxOk 7
      ⟨4769, 4833, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_457 :
    b6tc_00b_odBoxOk 7
      ⟨4833, 4897, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_458 :
    b6tc_00b_odBoxOk 7
      ⟨4897, 4961, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_459 :
    b6tc_00b_odBoxOk 7
      ⟨4961, 5089, 128, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_460 :
    b6tc_00b_odBoxOk 7
      ⟨5089, 5217, 128, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_461 :
    b6tc_00b_odBoxOk 7
      ⟨5217, 5345, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_462 :
    b6tc_00b_odBoxOk 7
      ⟨5345, 5473, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_463 :
    b6tc_00b_odBoxOk 7
      ⟨5473, 5601, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_464 :
    b6tc_00b_odBoxOk 7
      ⟨5601, 5729, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_465 :
    b6tc_00b_odBoxOk 7
      ⟨5729, 5857, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_466 :
    b6tc_00b_odBoxOk 7
      ⟨5857, 5985, 128, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_467 :
    b6tc_00b_odBoxOk 7
      ⟨5985, 6113, 128, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_468 :
    b6tc_00b_odBoxOk 7
      ⟨6113, 6241, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_469 :
    b6tc_00b_odBoxOk 7
      ⟨6241, 6369, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_470 :
    b6tc_00b_odBoxOk 7
      ⟨6369, 6497, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_471 :
    b6tc_00b_odBoxOk 7
      ⟨6497, 6625, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_472 :
    b6tc_00b_odBoxOk 7
      ⟨6625, 6753, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_473 :
    b6tc_00b_odBoxOk 7
      ⟨6753, 6881, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_474 :
    b6tc_00b_odBoxOk 7
      ⟨6881, 7009, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_475 :
    b6tc_00b_odBoxOk 7
      ⟨7009, 7137, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_476 :
    b6tc_00b_odBoxOk 7
      ⟨7137, 7265, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_477 :
    b6tc_00b_odBoxOk 7
      ⟨7265, 7393, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_478 :
    b6tc_00b_odBoxOk 7
      ⟨7393, 7521, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_479 :
    b6tc_00b_odBoxOk 7
      ⟨7521, 7680, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6tc_00b_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 7
      60 1
      1097 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 7
      60 1
      8 1 (b6tc_00b_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_59 <|
  hr
private theorem b6tc_00b_od7_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 7
      60 1
      1134 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 7
      60 1
      1097 128 (b6tc_00b_od7_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_119 <|
  hr
private theorem b6tc_00b_od7_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 7
      60 1
      1247 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 7
      60 1
      1134 128 (b6tc_00b_od7_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_179 <|
  hr
private theorem b6tc_00b_od7_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 7
      60 1
      1487 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 7
      60 1
      1247 128 (b6tc_00b_od7_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_239 <|
  hr
private theorem b6tc_00b_od7_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 7
      60 1
      1623 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 7
      60 1
      1487 128 (b6tc_00b_od7_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_299 <|
  hr
private theorem b6tc_00b_od7_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 7
      60 1
      1865 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 7
      60 1
      1623 128 (b6tc_00b_od7_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_359 <|
  hr
private theorem b6tc_00b_od7_ok_s6 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 7
      60 1
      2913 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 7
      60 1
      1865 128 (b6tc_00b_od7_boxes_c6 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_374 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_375 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_376 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_377 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_378 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_379 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_380 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_381 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_382 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_383 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_384 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_385 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_386 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_387 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_388 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_389 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_390 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_391 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_392 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_393 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_394 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_395 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_396 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_397 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_398 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_399 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_400 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_401 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_402 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_403 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_404 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_405 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_406 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_407 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_408 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_409 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_410 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_411 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_412 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_413 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_414 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_415 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_416 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_417 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_418 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_419 <|
  hr
private theorem b6tc_00b_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 7
      60 1
      2913 128 b6tc_00b_od7_boxes_c7 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_420 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_421 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_422 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_423 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_424 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_425 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_426 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_427 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_428 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_429 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_430 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_431 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_432 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_433 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_434 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_435 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_436 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_437 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_438 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_439 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_440 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_441 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_442 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_443 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_444 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_445 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_446 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_447 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_448 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_449 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_450 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_451 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_452 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_453 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_454 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_455 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_456 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_457 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_458 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_459 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_460 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_461 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_462 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_463 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_464 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_465 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_466 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_467 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_468 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_469 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_470 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_471 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_472 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_473 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_474 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_475 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_476 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_477 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_478 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6tc_00b_od7_479 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6tc_00b_od7_ok :
    checkOddSpinBoxesFast s35_scale 15 s35_sqrt2I
      b6tc_00b_pPos b6tc_00b_pNeg b6tc_00b_pPosCol b6tc_00b_pNegCol
      82727 82734 223990 224000 160000 7
      60 1
      8 1 b6tc_00b_od7_boxes = true :=
  b6tc_00b_od7_ok_s0 <|
  b6tc_00b_od7_ok_s1 <|
  b6tc_00b_od7_ok_s2 <|
  b6tc_00b_od7_ok_s3 <|
  b6tc_00b_od7_ok_s4 <|
  b6tc_00b_od7_ok_s5 <|
  b6tc_00b_od7_ok_s6 <|
  b6tc_00b_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
