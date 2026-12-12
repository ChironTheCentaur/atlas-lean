/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC07bCore

/-!
# Mixed Odd Chunk 2 for `[0.5165,0.517]x[1.3775,1.378]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9sc_07b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_07b_od2_0 :
    m9sc_07b_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_1 :
    m9sc_07b_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_2 :
    m9sc_07b_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_3 :
    m9sc_07b_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_4 :
    m9sc_07b_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_5 :
    m9sc_07b_odBoxOk 2
      ⟨54, 55, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_6 :
    m9sc_07b_odBoxOk 2
      ⟨55, 56, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_7 :
    m9sc_07b_odBoxOk 2
      ⟨224, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_8 :
    m9sc_07b_odBoxOk 2
      ⟨225, 226, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_9 :
    m9sc_07b_odBoxOk 2
      ⟨226, 227, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_10 :
    m9sc_07b_odBoxOk 2
      ⟨227, 228, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_11 :
    m9sc_07b_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_12 :
    m9sc_07b_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_13 :
    m9sc_07b_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_14 :
    m9sc_07b_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_15 :
    m9sc_07b_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_16 :
    m9sc_07b_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_17 :
    m9sc_07b_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_18 :
    m9sc_07b_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_19 :
    m9sc_07b_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_20 :
    m9sc_07b_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_21 :
    m9sc_07b_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_22 :
    m9sc_07b_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_23 :
    m9sc_07b_odBoxOk 2
      ⟨240, 241, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_24 :
    m9sc_07b_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_25 :
    m9sc_07b_odBoxOk 2
      ⟨242, 243, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_26 :
    m9sc_07b_odBoxOk 2
      ⟨486, 487, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_27 :
    m9sc_07b_odBoxOk 2
      ⟨487, 488, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_28 :
    m9sc_07b_odBoxOk 2
      ⟨488, 489, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_29 :
    m9sc_07b_odBoxOk 2
      ⟨489, 490, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_30 :
    m9sc_07b_odBoxOk 2
      ⟨490, 491, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_31 :
    m9sc_07b_odBoxOk 2
      ⟨491, 492, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_32 :
    m9sc_07b_odBoxOk 2
      ⟨492, 493, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_33 :
    m9sc_07b_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_34 :
    m9sc_07b_odBoxOk 2
      ⟨494, 495, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_35 :
    m9sc_07b_odBoxOk 2
      ⟨495, 496, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_36 :
    m9sc_07b_odBoxOk 2
      ⟨496, 497, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_37 :
    m9sc_07b_odBoxOk 2
      ⟨497, 498, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_38 :
    m9sc_07b_odBoxOk 2
      ⟨498, 499, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_39 :
    m9sc_07b_odBoxOk 2
      ⟨998, 999, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_40 :
    m9sc_07b_odBoxOk 2
      ⟨999, 1000, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_41 :
    m9sc_07b_odBoxOk 2
      ⟨1000, 1001, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_42 :
    m9sc_07b_odBoxOk 2
      ⟨1001, 1002, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_43 :
    m9sc_07b_odBoxOk 2
      ⟨1002, 1003, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_44 :
    m9sc_07b_odBoxOk 2
      ⟨1003, 1004, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_45 :
    m9sc_07b_odBoxOk 2
      ⟨1004, 1005, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_46 :
    m9sc_07b_odBoxOk 2
      ⟨1005, 1006, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_47 :
    m9sc_07b_odBoxOk 2
      ⟨1006, 1007, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_48 :
    m9sc_07b_odBoxOk 2
      ⟨1007, 1008, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_49 :
    m9sc_07b_odBoxOk 2
      ⟨1008, 1009, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_50 :
    m9sc_07b_odBoxOk 2
      ⟨1009, 1010, 256, 51, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_51 :
    m9sc_07b_odBoxOk 2
      ⟨2020, 2021, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_52 :
    m9sc_07b_odBoxOk 2
      ⟨2021, 2022, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_53 :
    m9sc_07b_odBoxOk 2
      ⟨2022, 2023, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_54 :
    m9sc_07b_odBoxOk 2
      ⟨2023, 2024, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_55 :
    m9sc_07b_odBoxOk 2
      ⟨2024, 2025, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_56 :
    m9sc_07b_odBoxOk 2
      ⟨2025, 2026, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_57 :
    m9sc_07b_odBoxOk 2
      ⟨2026, 2027, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_58 :
    m9sc_07b_odBoxOk 2
      ⟨2027, 2028, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_59 :
    m9sc_07b_odBoxOk 2
      ⟨2028, 2029, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_60 :
    m9sc_07b_odBoxOk 2
      ⟨2029, 2030, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_61 :
    m9sc_07b_odBoxOk 2
      ⟨2030, 2031, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_62 :
    m9sc_07b_odBoxOk 2
      ⟨2031, 2032, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_63 :
    m9sc_07b_odBoxOk 2
      ⟨2032, 2033, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_64 :
    m9sc_07b_odBoxOk 2
      ⟨2033, 2034, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_65 :
    m9sc_07b_odBoxOk 2
      ⟨2034, 2035, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_66 :
    m9sc_07b_odBoxOk 2
      ⟨2035, 2036, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_67 :
    m9sc_07b_odBoxOk 2
      ⟨2036, 2037, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_68 :
    m9sc_07b_odBoxOk 2
      ⟨2037, 2038, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_69 :
    m9sc_07b_odBoxOk 2
      ⟨2038, 2039, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_70 :
    m9sc_07b_odBoxOk 2
      ⟨2039, 2040, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_71 :
    m9sc_07b_odBoxOk 2
      ⟨1020, 1021, 256, 51, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_72 :
    m9sc_07b_odBoxOk 2
      ⟨1021, 1022, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_73 :
    m9sc_07b_odBoxOk 2
      ⟨1022, 1023, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_74 :
    m9sc_07b_odBoxOk 2
      ⟨1023, 1024, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_75 :
    m9sc_07b_odBoxOk 2
      ⟨1024, 1025, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_76 :
    m9sc_07b_odBoxOk 2
      ⟨1025, 1026, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_77 :
    m9sc_07b_odBoxOk 2
      ⟨1026, 1027, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_78 :
    m9sc_07b_odBoxOk 2
      ⟨1027, 1028, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_79 :
    m9sc_07b_odBoxOk 2
      ⟨1028, 1029, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_80 :
    m9sc_07b_odBoxOk 2
      ⟨1029, 1030, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_81 :
    m9sc_07b_odBoxOk 2
      ⟨1030, 1031, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_82 :
    m9sc_07b_odBoxOk 2
      ⟨1031, 1032, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_83 :
    m9sc_07b_odBoxOk 2
      ⟨1032, 1033, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_84 :
    m9sc_07b_odBoxOk 2
      ⟨1033, 1034, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_85 :
    m9sc_07b_odBoxOk 2
      ⟨1034, 1035, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_86 :
    m9sc_07b_odBoxOk 2
      ⟨1035, 1037, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_87 :
    m9sc_07b_odBoxOk 2
      ⟨1037, 1039, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_88 :
    m9sc_07b_odBoxOk 2
      ⟨1039, 1041, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_89 :
    m9sc_07b_odBoxOk 2
      ⟨1041, 1043, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_90 :
    m9sc_07b_odBoxOk 2
      ⟨1043, 1045, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_91 :
    m9sc_07b_odBoxOk 2
      ⟨1045, 1047, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_92 :
    m9sc_07b_odBoxOk 2
      ⟨1047, 1049, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_93 :
    m9sc_07b_odBoxOk 2
      ⟨1049, 1051, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_94 :
    m9sc_07b_odBoxOk 2
      ⟨1051, 1053, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_95 :
    m9sc_07b_odBoxOk 2
      ⟨1053, 1055, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_96 :
    m9sc_07b_odBoxOk 2
      ⟨1055, 1057, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_97 :
    m9sc_07b_odBoxOk 2
      ⟨1057, 1059, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_98 :
    m9sc_07b_odBoxOk 2
      ⟨1059, 1061, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_99 :
    m9sc_07b_odBoxOk 2
      ⟨1061, 1063, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_100 :
    m9sc_07b_odBoxOk 2
      ⟨1063, 1065, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_101 :
    m9sc_07b_odBoxOk 2
      ⟨1065, 1067, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_102 :
    m9sc_07b_odBoxOk 2
      ⟨1067, 1069, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_103 :
    m9sc_07b_odBoxOk 2
      ⟨1069, 1071, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_104 :
    m9sc_07b_odBoxOk 2
      ⟨1071, 1073, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_105 :
    m9sc_07b_odBoxOk 2
      ⟨1073, 1075, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_106 :
    m9sc_07b_odBoxOk 2
      ⟨1075, 1077, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_107 :
    m9sc_07b_odBoxOk 2
      ⟨1077, 1079, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_108 :
    m9sc_07b_odBoxOk 2
      ⟨1079, 1081, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_109 :
    m9sc_07b_odBoxOk 2
      ⟨1081, 1083, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_110 :
    m9sc_07b_odBoxOk 2
      ⟨1083, 1085, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_111 :
    m9sc_07b_odBoxOk 2
      ⟨1085, 1087, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_112 :
    m9sc_07b_odBoxOk 2
      ⟨1087, 1089, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_113 :
    m9sc_07b_odBoxOk 2
      ⟨1089, 1091, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_114 :
    m9sc_07b_odBoxOk 2
      ⟨1091, 1093, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_115 :
    m9sc_07b_odBoxOk 2
      ⟨1093, 1095, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_116 :
    m9sc_07b_odBoxOk 2
      ⟨1095, 1097, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_117 :
    m9sc_07b_odBoxOk 2
      ⟨1097, 1099, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_118 :
    m9sc_07b_odBoxOk 2
      ⟨1099, 1101, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_119 :
    m9sc_07b_odBoxOk 2
      ⟨1101, 1103, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_120 :
    m9sc_07b_odBoxOk 2
      ⟨1103, 1105, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_121 :
    m9sc_07b_odBoxOk 2
      ⟨1105, 1107, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_122 :
    m9sc_07b_odBoxOk 2
      ⟨1107, 1109, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_123 :
    m9sc_07b_odBoxOk 2
      ⟨1109, 1111, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_124 :
    m9sc_07b_odBoxOk 2
      ⟨1111, 1113, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_125 :
    m9sc_07b_odBoxOk 2
      ⟨1113, 1115, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_126 :
    m9sc_07b_odBoxOk 2
      ⟨1115, 1117, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_127 :
    m9sc_07b_odBoxOk 2
      ⟨1117, 1119, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_128 :
    m9sc_07b_odBoxOk 2
      ⟨1119, 1121, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_129 :
    m9sc_07b_odBoxOk 2
      ⟨1121, 1123, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_130 :
    m9sc_07b_odBoxOk 2
      ⟨1123, 1125, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_131 :
    m9sc_07b_odBoxOk 2
      ⟨1125, 1127, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_132 :
    m9sc_07b_odBoxOk 2
      ⟨1127, 1129, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_133 :
    m9sc_07b_odBoxOk 2
      ⟨1129, 1131, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_134 :
    m9sc_07b_odBoxOk 2
      ⟨1131, 1133, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_135 :
    m9sc_07b_odBoxOk 2
      ⟨1133, 1135, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_136 :
    m9sc_07b_odBoxOk 2
      ⟨1135, 1137, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_137 :
    m9sc_07b_odBoxOk 2
      ⟨1137, 1139, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_138 :
    m9sc_07b_odBoxOk 2
      ⟨1139, 1141, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_139 :
    m9sc_07b_odBoxOk 2
      ⟨1141, 1143, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_140 :
    m9sc_07b_odBoxOk 2
      ⟨1143, 1145, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_141 :
    m9sc_07b_odBoxOk 2
      ⟨1145, 1147, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_142 :
    m9sc_07b_odBoxOk 2
      ⟨1147, 1149, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_143 :
    m9sc_07b_odBoxOk 2
      ⟨1149, 1151, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_144 :
    m9sc_07b_odBoxOk 2
      ⟨1151, 1153, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_145 :
    m9sc_07b_odBoxOk 2
      ⟨1153, 1155, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_146 :
    m9sc_07b_odBoxOk 2
      ⟨1155, 1157, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_147 :
    m9sc_07b_odBoxOk 2
      ⟨1157, 1159, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_148 :
    m9sc_07b_odBoxOk 2
      ⟨1159, 1161, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_149 :
    m9sc_07b_odBoxOk 2
      ⟨1161, 1163, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_150 :
    m9sc_07b_odBoxOk 2
      ⟨1163, 1165, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_151 :
    m9sc_07b_odBoxOk 2
      ⟨1165, 1167, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_152 :
    m9sc_07b_odBoxOk 2
      ⟨1167, 1169, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_153 :
    m9sc_07b_odBoxOk 2
      ⟨1169, 1171, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_154 :
    m9sc_07b_odBoxOk 2
      ⟨1171, 1173, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_155 :
    m9sc_07b_odBoxOk 2
      ⟨1173, 1175, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_156 :
    m9sc_07b_odBoxOk 2
      ⟨1175, 1177, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_157 :
    m9sc_07b_odBoxOk 2
      ⟨1177, 1179, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_158 :
    m9sc_07b_odBoxOk 2
      ⟨1179, 1181, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_159 :
    m9sc_07b_odBoxOk 2
      ⟨1181, 1183, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_160 :
    m9sc_07b_odBoxOk 2
      ⟨1183, 1185, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_161 :
    m9sc_07b_odBoxOk 2
      ⟨1185, 1187, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_162 :
    m9sc_07b_odBoxOk 2
      ⟨1187, 1189, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_163 :
    m9sc_07b_odBoxOk 2
      ⟨1189, 1191, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_164 :
    m9sc_07b_odBoxOk 2
      ⟨1191, 1193, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_165 :
    m9sc_07b_odBoxOk 2
      ⟨1193, 1195, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_166 :
    m9sc_07b_odBoxOk 2
      ⟨1195, 1197, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_167 :
    m9sc_07b_odBoxOk 2
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_168 :
    m9sc_07b_odBoxOk 2
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_169 :
    m9sc_07b_odBoxOk 2
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_170 :
    m9sc_07b_odBoxOk 2
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_171 :
    m9sc_07b_odBoxOk 2
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_172 :
    m9sc_07b_odBoxOk 2
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_173 :
    m9sc_07b_odBoxOk 2
      ⟨1209, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_174 :
    m9sc_07b_odBoxOk 2
      ⟨1211, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_175 :
    m9sc_07b_odBoxOk 2
      ⟨1213, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_176 :
    m9sc_07b_odBoxOk 2
      ⟨1215, 1217, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_177 :
    m9sc_07b_odBoxOk 2
      ⟨1217, 1219, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_178 :
    m9sc_07b_odBoxOk 2
      ⟨1219, 1221, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_179 :
    m9sc_07b_odBoxOk 2
      ⟨1221, 1223, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_180 :
    m9sc_07b_odBoxOk 2
      ⟨1223, 1225, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_181 :
    m9sc_07b_odBoxOk 2
      ⟨1225, 1227, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_182 :
    m9sc_07b_odBoxOk 2
      ⟨1227, 1231, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_183 :
    m9sc_07b_odBoxOk 2
      ⟨1231, 1235, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_184 :
    m9sc_07b_odBoxOk 2
      ⟨1235, 1239, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_185 :
    m9sc_07b_odBoxOk 2
      ⟨1239, 1243, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_186 :
    m9sc_07b_odBoxOk 2
      ⟨1243, 1247, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_187 :
    m9sc_07b_odBoxOk 2
      ⟨1247, 1251, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_188 :
    m9sc_07b_odBoxOk 2
      ⟨1251, 1255, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_189 :
    m9sc_07b_odBoxOk 2
      ⟨1255, 1259, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_190 :
    m9sc_07b_odBoxOk 2
      ⟨1259, 1263, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_191 :
    m9sc_07b_odBoxOk 2
      ⟨1263, 1267, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_192 :
    m9sc_07b_odBoxOk 2
      ⟨1267, 1271, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_193 :
    m9sc_07b_odBoxOk 2
      ⟨1271, 1275, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_194 :
    m9sc_07b_odBoxOk 2
      ⟨1275, 1279, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_195 :
    m9sc_07b_odBoxOk 2
      ⟨1279, 1283, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_196 :
    m9sc_07b_odBoxOk 2
      ⟨1283, 1287, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_197 :
    m9sc_07b_odBoxOk 2
      ⟨1287, 1291, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_198 :
    m9sc_07b_odBoxOk 2
      ⟨1291, 1295, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_199 :
    m9sc_07b_odBoxOk 2
      ⟨1295, 1299, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_200 :
    m9sc_07b_odBoxOk 2
      ⟨1299, 1303, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_201 :
    m9sc_07b_odBoxOk 2
      ⟨1303, 1307, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_202 :
    m9sc_07b_odBoxOk 2
      ⟨1307, 1311, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_203 :
    m9sc_07b_odBoxOk 2
      ⟨1311, 1315, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_204 :
    m9sc_07b_odBoxOk 2
      ⟨1315, 1319, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_205 :
    m9sc_07b_odBoxOk 2
      ⟨1319, 1323, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_206 :
    m9sc_07b_odBoxOk 2
      ⟨1323, 1327, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_207 :
    m9sc_07b_odBoxOk 2
      ⟨1327, 1331, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_208 :
    m9sc_07b_odBoxOk 2
      ⟨1331, 1335, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_209 :
    m9sc_07b_odBoxOk 2
      ⟨1335, 1339, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_210 :
    m9sc_07b_odBoxOk 2
      ⟨1339, 1343, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_211 :
    m9sc_07b_odBoxOk 2
      ⟨1343, 1347, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_212 :
    m9sc_07b_odBoxOk 2
      ⟨1347, 1351, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_213 :
    m9sc_07b_odBoxOk 2
      ⟨1351, 1355, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_214 :
    m9sc_07b_odBoxOk 2
      ⟨1355, 1359, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_215 :
    m9sc_07b_odBoxOk 2
      ⟨1359, 1363, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_216 :
    m9sc_07b_odBoxOk 2
      ⟨1363, 1371, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_217 :
    m9sc_07b_odBoxOk 2
      ⟨1371, 1379, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_218 :
    m9sc_07b_odBoxOk 2
      ⟨1379, 1387, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_219 :
    m9sc_07b_odBoxOk 2
      ⟨1387, 1395, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_220 :
    m9sc_07b_odBoxOk 2
      ⟨1395, 1403, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_221 :
    m9sc_07b_odBoxOk 2
      ⟨1403, 1411, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_222 :
    m9sc_07b_odBoxOk 2
      ⟨1411, 1419, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_223 :
    m9sc_07b_odBoxOk 2
      ⟨1419, 1427, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_224 :
    m9sc_07b_odBoxOk 2
      ⟨1427, 1435, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_225 :
    m9sc_07b_odBoxOk 2
      ⟨1435, 1443, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_226 :
    m9sc_07b_odBoxOk 2
      ⟨1443, 1451, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_227 :
    m9sc_07b_odBoxOk 2
      ⟨1451, 1459, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_228 :
    m9sc_07b_odBoxOk 2
      ⟨1459, 1467, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_229 :
    m9sc_07b_odBoxOk 2
      ⟨1467, 1475, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_230 :
    m9sc_07b_odBoxOk 2
      ⟨1475, 1483, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_231 :
    m9sc_07b_odBoxOk 2
      ⟨1483, 1491, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_232 :
    m9sc_07b_odBoxOk 2
      ⟨1491, 1499, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_233 :
    m9sc_07b_odBoxOk 2
      ⟨1499, 1507, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_234 :
    m9sc_07b_odBoxOk 2
      ⟨1507, 1515, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_235 :
    m9sc_07b_odBoxOk 2
      ⟨1515, 1523, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_236 :
    m9sc_07b_odBoxOk 2
      ⟨1523, 1531, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_237 :
    m9sc_07b_odBoxOk 2
      ⟨1531, 1539, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_238 :
    m9sc_07b_odBoxOk 2
      ⟨1539, 1547, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_239 :
    m9sc_07b_odBoxOk 2
      ⟨1547, 1555, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_240 :
    m9sc_07b_odBoxOk 2
      ⟨1555, 1563, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_241 :
    m9sc_07b_odBoxOk 2
      ⟨1563, 1571, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_242 :
    m9sc_07b_odBoxOk 2
      ⟨1571, 1579, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_243 :
    m9sc_07b_odBoxOk 2
      ⟨1579, 1587, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_244 :
    m9sc_07b_odBoxOk 2
      ⟨1587, 1595, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_245 :
    m9sc_07b_odBoxOk 2
      ⟨1595, 1603, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_246 :
    m9sc_07b_odBoxOk 2
      ⟨1603, 1611, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_247 :
    m9sc_07b_odBoxOk 2
      ⟨1611, 1619, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_248 :
    m9sc_07b_odBoxOk 2
      ⟨1619, 1627, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_249 :
    m9sc_07b_odBoxOk 2
      ⟨1627, 1635, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_250 :
    m9sc_07b_odBoxOk 2
      ⟨1635, 1643, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_251 :
    m9sc_07b_odBoxOk 2
      ⟨1643, 1651, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_252 :
    m9sc_07b_odBoxOk 2
      ⟨1651, 1655, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_253 :
    m9sc_07b_odBoxOk 2
      ⟨1655, 1659, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_254 :
    m9sc_07b_odBoxOk 2
      ⟨1659, 1663, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_255 :
    m9sc_07b_odBoxOk 2
      ⟨1663, 1667, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_256 :
    m9sc_07b_odBoxOk 2
      ⟨1667, 1671, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_257 :
    m9sc_07b_odBoxOk 2
      ⟨1671, 1675, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_258 :
    m9sc_07b_odBoxOk 2
      ⟨1675, 1679, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_259 :
    m9sc_07b_odBoxOk 2
      ⟨1679, 1683, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_260 :
    m9sc_07b_odBoxOk 2
      ⟨1683, 1687, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_261 :
    m9sc_07b_odBoxOk 2
      ⟨1687, 1691, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_262 :
    m9sc_07b_odBoxOk 2
      ⟨1691, 1695, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_263 :
    m9sc_07b_odBoxOk 2
      ⟨1695, 1699, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_264 :
    m9sc_07b_odBoxOk 2
      ⟨1699, 1703, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_265 :
    m9sc_07b_odBoxOk 2
      ⟨1703, 1707, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_266 :
    m9sc_07b_odBoxOk 2
      ⟨1707, 1711, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_267 :
    m9sc_07b_odBoxOk 2
      ⟨1711, 1715, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_268 :
    m9sc_07b_odBoxOk 2
      ⟨1715, 1719, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_269 :
    m9sc_07b_odBoxOk 2
      ⟨1719, 1727, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_270 :
    m9sc_07b_odBoxOk 2
      ⟨1727, 1735, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_271 :
    m9sc_07b_odBoxOk 2
      ⟨1735, 1743, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_272 :
    m9sc_07b_odBoxOk 2
      ⟨1743, 1751, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_273 :
    m9sc_07b_odBoxOk 2
      ⟨1751, 1759, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_274 :
    m9sc_07b_odBoxOk 2
      ⟨1759, 1767, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_275 :
    m9sc_07b_odBoxOk 2
      ⟨1767, 1775, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_276 :
    m9sc_07b_odBoxOk 2
      ⟨1775, 1783, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_277 :
    m9sc_07b_odBoxOk 2
      ⟨1783, 1791, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_278 :
    m9sc_07b_odBoxOk 2
      ⟨1791, 1799, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_279 :
    m9sc_07b_odBoxOk 2
      ⟨1799, 1807, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_280 :
    m9sc_07b_odBoxOk 2
      ⟨1807, 1815, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_281 :
    m9sc_07b_odBoxOk 2
      ⟨1815, 1823, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_282 :
    m9sc_07b_odBoxOk 2
      ⟨1823, 1831, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_283 :
    m9sc_07b_odBoxOk 2
      ⟨1831, 1839, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_284 :
    m9sc_07b_odBoxOk 2
      ⟨1839, 1847, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_285 :
    m9sc_07b_odBoxOk 2
      ⟨1847, 1855, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_286 :
    m9sc_07b_odBoxOk 2
      ⟨1855, 1863, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_287 :
    m9sc_07b_odBoxOk 2
      ⟨1863, 1871, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_288 :
    m9sc_07b_odBoxOk 2
      ⟨1871, 1879, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_289 :
    m9sc_07b_odBoxOk 2
      ⟨1879, 1887, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_290 :
    m9sc_07b_odBoxOk 2
      ⟨1887, 1895, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_291 :
    m9sc_07b_odBoxOk 2
      ⟨1895, 1903, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_292 :
    m9sc_07b_odBoxOk 2
      ⟨1903, 1919, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_293 :
    m9sc_07b_odBoxOk 2
      ⟨1919, 1935, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_294 :
    m9sc_07b_odBoxOk 2
      ⟨1935, 1951, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_295 :
    m9sc_07b_odBoxOk 2
      ⟨1951, 1967, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_296 :
    m9sc_07b_odBoxOk 2
      ⟨1967, 1983, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_297 :
    m9sc_07b_odBoxOk 2
      ⟨1983, 1999, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_298 :
    m9sc_07b_odBoxOk 2
      ⟨1999, 2015, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_299 :
    m9sc_07b_odBoxOk 2
      ⟨2015, 2031, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_300 :
    m9sc_07b_odBoxOk 2
      ⟨2031, 2047, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_301 :
    m9sc_07b_odBoxOk 2
      ⟨2047, 2063, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_302 :
    m9sc_07b_odBoxOk 2
      ⟨2063, 2079, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_303 :
    m9sc_07b_odBoxOk 2
      ⟨2079, 2095, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_304 :
    m9sc_07b_odBoxOk 2
      ⟨2095, 2111, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_305 :
    m9sc_07b_odBoxOk 2
      ⟨2111, 2127, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_306 :
    m9sc_07b_odBoxOk 2
      ⟨2127, 2143, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_307 :
    m9sc_07b_odBoxOk 2
      ⟨2143, 2159, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_308 :
    m9sc_07b_odBoxOk 2
      ⟨2159, 2191, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_309 :
    m9sc_07b_odBoxOk 2
      ⟨2191, 2223, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_310 :
    m9sc_07b_odBoxOk 2
      ⟨2223, 2255, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_311 :
    m9sc_07b_odBoxOk 2
      ⟨2255, 2287, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_312 :
    m9sc_07b_odBoxOk 2
      ⟨2287, 2319, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_313 :
    m9sc_07b_odBoxOk 2
      ⟨2319, 2351, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_314 :
    m9sc_07b_odBoxOk 2
      ⟨2351, 2383, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_315 :
    m9sc_07b_odBoxOk 2
      ⟨2383, 2415, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_316 :
    m9sc_07b_odBoxOk 2
      ⟨2415, 2447, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_317 :
    m9sc_07b_odBoxOk 2
      ⟨2447, 2479, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_318 :
    m9sc_07b_odBoxOk 2
      ⟨2479, 2511, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_319 :
    m9sc_07b_odBoxOk 2
      ⟨2511, 2543, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_320 :
    m9sc_07b_odBoxOk 2
      ⟨2543, 2575, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_321 :
    m9sc_07b_odBoxOk 2
      ⟨2575, 2607, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_322 :
    m9sc_07b_odBoxOk 2
      ⟨2607, 2639, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_323 :
    m9sc_07b_odBoxOk 2
      ⟨2639, 2671, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_324 :
    m9sc_07b_odBoxOk 2
      ⟨2671, 2735, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_325 :
    m9sc_07b_odBoxOk 2
      ⟨2735, 2799, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_326 :
    m9sc_07b_odBoxOk 2
      ⟨2799, 2863, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_327 :
    m9sc_07b_odBoxOk 2
      ⟨2863, 2927, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_328 :
    m9sc_07b_odBoxOk 2
      ⟨2927, 2991, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_329 :
    m9sc_07b_odBoxOk 2
      ⟨2991, 3055, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_330 :
    m9sc_07b_odBoxOk 2
      ⟨3055, 3119, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_331 :
    m9sc_07b_odBoxOk 2
      ⟨3119, 3183, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_332 :
    m9sc_07b_odBoxOk 2
      ⟨3183, 3247, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_333 :
    m9sc_07b_odBoxOk 2
      ⟨3247, 3311, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_334 :
    m9sc_07b_odBoxOk 2
      ⟨3311, 3375, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_335 :
    m9sc_07b_odBoxOk 2
      ⟨3375, 3439, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_336 :
    m9sc_07b_odBoxOk 2
      ⟨3439, 3503, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_337 :
    m9sc_07b_odBoxOk 2
      ⟨3503, 3567, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_338 :
    m9sc_07b_odBoxOk 2
      ⟨3567, 3631, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_339 :
    m9sc_07b_odBoxOk 2
      ⟨3631, 3695, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_340 :
    m9sc_07b_odBoxOk 2
      ⟨3695, 3823, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_341 :
    m9sc_07b_odBoxOk 2
      ⟨3823, 3951, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_342 :
    m9sc_07b_odBoxOk 2
      ⟨3951, 4079, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_343 :
    m9sc_07b_odBoxOk 2
      ⟨4079, 4207, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_344 :
    m9sc_07b_odBoxOk 2
      ⟨4207, 4335, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_345 :
    m9sc_07b_odBoxOk 2
      ⟨4335, 4463, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_346 :
    m9sc_07b_odBoxOk 2
      ⟨4463, 4591, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_347 :
    m9sc_07b_odBoxOk 2
      ⟨4591, 4719, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_348 :
    m9sc_07b_odBoxOk 2
      ⟨4719, 4847, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_349 :
    m9sc_07b_odBoxOk 2
      ⟨4847, 4975, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_350 :
    m9sc_07b_odBoxOk 2
      ⟨4975, 5103, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_351 :
    m9sc_07b_odBoxOk 2
      ⟨5103, 5231, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_352 :
    m9sc_07b_odBoxOk 2
      ⟨5231, 5359, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_353 :
    m9sc_07b_odBoxOk 2
      ⟨5359, 5487, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_354 :
    m9sc_07b_odBoxOk 2
      ⟨5487, 5615, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_355 :
    m9sc_07b_odBoxOk 2
      ⟨5615, 5871, 256, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_356 :
    m9sc_07b_odBoxOk 2
      ⟨5871, 6127, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_357 :
    m9sc_07b_odBoxOk 2
      ⟨6127, 6383, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_358 :
    m9sc_07b_odBoxOk 2
      ⟨6383, 6639, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_359 :
    m9sc_07b_odBoxOk 2
      ⟨6639, 6895, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_360 :
    m9sc_07b_odBoxOk 2
      ⟨6895, 7151, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_361 :
    m9sc_07b_odBoxOk 2
      ⟨7151, 7407, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_362 :
    m9sc_07b_odBoxOk 2
      ⟨7407, 7663, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_363 :
    m9sc_07b_odBoxOk 2
      ⟨7663, 7919, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_364 :
    m9sc_07b_odBoxOk 2
      ⟨7919, 8175, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_365 :
    m9sc_07b_odBoxOk 2
      ⟨8175, 8431, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_366 :
    m9sc_07b_odBoxOk 2
      ⟨8431, 8687, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_367 :
    m9sc_07b_odBoxOk 2
      ⟨8687, 8943, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_368 :
    m9sc_07b_odBoxOk 2
      ⟨8943, 9199, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_369 :
    m9sc_07b_odBoxOk 2
      ⟨9199, 9455, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_370 :
    m9sc_07b_odBoxOk 2
      ⟨9455, 9967, 256, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_371 :
    m9sc_07b_odBoxOk 2
      ⟨9967, 10479, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_372 :
    m9sc_07b_odBoxOk 2
      ⟨10479, 10991, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_373 :
    m9sc_07b_odBoxOk 2
      ⟨10991, 11503, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_374 :
    m9sc_07b_odBoxOk 2
      ⟨23006, 23791, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_375 :
    m9sc_07b_odBoxOk 2
      ⟨23791, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07b_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2
      48 1
      2029 512 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2
      48 1
      3 1 (m9sc_07b_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_59 <|
  hr
private theorem m9sc_07b_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2
      48 1
      1103 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2
      48 1
      2029 512 (m9sc_07b_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_119 <|
  hr
private theorem m9sc_07b_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2
      48 1
      1223 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2
      48 1
      1103 256 (m9sc_07b_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_179 <|
  hr
private theorem m9sc_07b_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2
      48 1
      1555 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2
      48 1
      1223 256 (m9sc_07b_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_239 <|
  hr
private theorem m9sc_07b_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2
      48 1
      2031 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2
      48 1
      1555 256 (m9sc_07b_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_299 <|
  hr
private theorem m9sc_07b_od2_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2
      48 1
      6895 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2
      48 1
      2031 256 (m9sc_07b_od2_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_359 <|
  hr
private theorem m9sc_07b_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2
      48 1
      6895 256 m9sc_07b_od2_boxes_c6 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_374 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07b_od2_375 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sc_07b_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07b_pPos m9sc_07b_pNeg m9sc_07b_pPosCol m9sc_07b_pNegCol
      1033 1034 2755 2756 2000 2
      48 1
      3 1 m9sc_07b_od2_boxes = true :=
  m9sc_07b_od2_ok_s0 <|
  m9sc_07b_od2_ok_s1 <|
  m9sc_07b_od2_ok_s2 <|
  m9sc_07b_od2_ok_s3 <|
  m9sc_07b_od2_ok_s4 <|
  m9sc_07b_od2_ok_s5 <|
  m9sc_07b_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
