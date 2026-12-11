/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA05baCore

/-!
# Mixed Odd Chunk 2 for `[0.5165,0.517]x[1.374062,1.374844]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9aba_05ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_05ba_od2_0 :
    m9aba_05ba_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_1 :
    m9aba_05ba_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_2 :
    m9aba_05ba_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_3 :
    m9aba_05ba_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_4 :
    m9aba_05ba_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_5 :
    m9aba_05ba_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_6 :
    m9aba_05ba_odBoxOk 2
      ⟨55, 56, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_7 :
    m9aba_05ba_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_8 :
    m9aba_05ba_odBoxOk 2
      ⟨113, 114, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_9 :
    m9aba_05ba_odBoxOk 2
      ⟨114, 115, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_10 :
    m9aba_05ba_odBoxOk 2
      ⟨230, 231, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_11 :
    m9aba_05ba_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_12 :
    m9aba_05ba_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_13 :
    m9aba_05ba_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_14 :
    m9aba_05ba_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_15 :
    m9aba_05ba_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_16 :
    m9aba_05ba_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_17 :
    m9aba_05ba_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_18 :
    m9aba_05ba_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_19 :
    m9aba_05ba_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_20 :
    m9aba_05ba_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_21 :
    m9aba_05ba_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_22 :
    m9aba_05ba_odBoxOk 2
      ⟨242, 243, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_23 :
    m9aba_05ba_odBoxOk 2
      ⟨243, 244, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_24 :
    m9aba_05ba_odBoxOk 2
      ⟨244, 245, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_25 :
    m9aba_05ba_odBoxOk 2
      ⟨490, 491, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_26 :
    m9aba_05ba_odBoxOk 2
      ⟨491, 492, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_27 :
    m9aba_05ba_odBoxOk 2
      ⟨492, 493, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_28 :
    m9aba_05ba_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_29 :
    m9aba_05ba_odBoxOk 2
      ⟨494, 495, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_30 :
    m9aba_05ba_odBoxOk 2
      ⟨495, 496, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_31 :
    m9aba_05ba_odBoxOk 2
      ⟨496, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_32 :
    m9aba_05ba_odBoxOk 2
      ⟨497, 498, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_33 :
    m9aba_05ba_odBoxOk 2
      ⟨498, 499, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_34 :
    m9aba_05ba_odBoxOk 2
      ⟨499, 500, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_35 :
    m9aba_05ba_odBoxOk 2
      ⟨500, 501, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_36 :
    m9aba_05ba_odBoxOk 2
      ⟨501, 502, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_37 :
    m9aba_05ba_odBoxOk 2
      ⟨1004, 1005, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_38 :
    m9aba_05ba_odBoxOk 2
      ⟨1005, 1006, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_39 :
    m9aba_05ba_odBoxOk 2
      ⟨1006, 1007, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_40 :
    m9aba_05ba_odBoxOk 2
      ⟨1007, 1008, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_41 :
    m9aba_05ba_odBoxOk 2
      ⟨1008, 1009, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_42 :
    m9aba_05ba_odBoxOk 2
      ⟨1009, 1010, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_43 :
    m9aba_05ba_odBoxOk 2
      ⟨1010, 1011, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_44 :
    m9aba_05ba_odBoxOk 2
      ⟨1011, 1012, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_45 :
    m9aba_05ba_odBoxOk 2
      ⟨1012, 1013, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_46 :
    m9aba_05ba_odBoxOk 2
      ⟨1013, 1014, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_47 :
    m9aba_05ba_odBoxOk 2
      ⟨1014, 1015, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_48 :
    m9aba_05ba_odBoxOk 2
      ⟨1015, 1016, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_49 :
    m9aba_05ba_odBoxOk 2
      ⟨1016, 1017, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_50 :
    m9aba_05ba_odBoxOk 2
      ⟨1017, 1018, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_51 :
    m9aba_05ba_odBoxOk 2
      ⟨1018, 1019, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_52 :
    m9aba_05ba_odBoxOk 2
      ⟨1019, 1020, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_53 :
    m9aba_05ba_odBoxOk 2
      ⟨1020, 1021, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_54 :
    m9aba_05ba_odBoxOk 2
      ⟨1021, 1022, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_55 :
    m9aba_05ba_odBoxOk 2
      ⟨1022, 1023, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_56 :
    m9aba_05ba_odBoxOk 2
      ⟨1023, 1024, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_57 :
    m9aba_05ba_odBoxOk 2
      ⟨1024, 1025, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_58 :
    m9aba_05ba_odBoxOk 2
      ⟨1025, 1026, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_59 :
    m9aba_05ba_odBoxOk 2
      ⟨1026, 1027, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_60 :
    m9aba_05ba_odBoxOk 2
      ⟨1027, 1028, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_61 :
    m9aba_05ba_odBoxOk 2
      ⟨1028, 1029, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_62 :
    m9aba_05ba_odBoxOk 2
      ⟨1029, 1031, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_63 :
    m9aba_05ba_odBoxOk 2
      ⟨1031, 1033, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_64 :
    m9aba_05ba_odBoxOk 2
      ⟨1033, 1035, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_65 :
    m9aba_05ba_odBoxOk 2
      ⟨1035, 1037, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_66 :
    m9aba_05ba_odBoxOk 2
      ⟨1037, 1039, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_67 :
    m9aba_05ba_odBoxOk 2
      ⟨1039, 1041, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_68 :
    m9aba_05ba_odBoxOk 2
      ⟨1041, 1043, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_69 :
    m9aba_05ba_odBoxOk 2
      ⟨1043, 1045, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_70 :
    m9aba_05ba_odBoxOk 2
      ⟨1045, 1047, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_71 :
    m9aba_05ba_odBoxOk 2
      ⟨1047, 1049, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_72 :
    m9aba_05ba_odBoxOk 2
      ⟨1049, 1051, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_73 :
    m9aba_05ba_odBoxOk 2
      ⟨1051, 1053, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_74 :
    m9aba_05ba_odBoxOk 2
      ⟨1053, 1055, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_75 :
    m9aba_05ba_odBoxOk 2
      ⟨1055, 1057, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_76 :
    m9aba_05ba_odBoxOk 2
      ⟨1057, 1059, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_77 :
    m9aba_05ba_odBoxOk 2
      ⟨1059, 1061, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_78 :
    m9aba_05ba_odBoxOk 2
      ⟨1061, 1063, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_79 :
    m9aba_05ba_odBoxOk 2
      ⟨1063, 1065, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_80 :
    m9aba_05ba_odBoxOk 2
      ⟨1065, 1067, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_81 :
    m9aba_05ba_odBoxOk 2
      ⟨1067, 1069, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_82 :
    m9aba_05ba_odBoxOk 2
      ⟨1069, 1071, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_83 :
    m9aba_05ba_odBoxOk 2
      ⟨1071, 1073, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_84 :
    m9aba_05ba_odBoxOk 2
      ⟨1073, 1075, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_85 :
    m9aba_05ba_odBoxOk 2
      ⟨1075, 1077, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_86 :
    m9aba_05ba_odBoxOk 2
      ⟨1077, 1079, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_87 :
    m9aba_05ba_odBoxOk 2
      ⟨1079, 1081, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_88 :
    m9aba_05ba_odBoxOk 2
      ⟨1081, 1083, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_89 :
    m9aba_05ba_odBoxOk 2
      ⟨1083, 1085, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_90 :
    m9aba_05ba_odBoxOk 2
      ⟨1085, 1087, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_91 :
    m9aba_05ba_odBoxOk 2
      ⟨1087, 1089, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_92 :
    m9aba_05ba_odBoxOk 2
      ⟨1089, 1091, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_93 :
    m9aba_05ba_odBoxOk 2
      ⟨1091, 1093, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_94 :
    m9aba_05ba_odBoxOk 2
      ⟨1093, 1095, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_95 :
    m9aba_05ba_odBoxOk 2
      ⟨1095, 1097, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_96 :
    m9aba_05ba_odBoxOk 2
      ⟨1097, 1099, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_97 :
    m9aba_05ba_odBoxOk 2
      ⟨1099, 1101, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_98 :
    m9aba_05ba_odBoxOk 2
      ⟨1101, 1103, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_99 :
    m9aba_05ba_odBoxOk 2
      ⟨1103, 1105, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_100 :
    m9aba_05ba_odBoxOk 2
      ⟨1105, 1107, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_101 :
    m9aba_05ba_odBoxOk 2
      ⟨1107, 1109, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_102 :
    m9aba_05ba_odBoxOk 2
      ⟨1109, 1111, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_103 :
    m9aba_05ba_odBoxOk 2
      ⟨1111, 1113, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_104 :
    m9aba_05ba_odBoxOk 2
      ⟨1113, 1115, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_105 :
    m9aba_05ba_odBoxOk 2
      ⟨1115, 1117, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_106 :
    m9aba_05ba_odBoxOk 2
      ⟨1117, 1119, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_107 :
    m9aba_05ba_odBoxOk 2
      ⟨1119, 1121, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_108 :
    m9aba_05ba_odBoxOk 2
      ⟨1121, 1123, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_109 :
    m9aba_05ba_odBoxOk 2
      ⟨1123, 1125, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_110 :
    m9aba_05ba_odBoxOk 2
      ⟨1125, 1127, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_111 :
    m9aba_05ba_odBoxOk 2
      ⟨1127, 1129, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_112 :
    m9aba_05ba_odBoxOk 2
      ⟨1129, 1131, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_113 :
    m9aba_05ba_odBoxOk 2
      ⟨1131, 1133, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_114 :
    m9aba_05ba_odBoxOk 2
      ⟨1133, 1135, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_115 :
    m9aba_05ba_odBoxOk 2
      ⟨1135, 1137, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_116 :
    m9aba_05ba_odBoxOk 2
      ⟨1137, 1139, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_117 :
    m9aba_05ba_odBoxOk 2
      ⟨1139, 1141, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_118 :
    m9aba_05ba_odBoxOk 2
      ⟨1141, 1143, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_119 :
    m9aba_05ba_odBoxOk 2
      ⟨1143, 1145, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_120 :
    m9aba_05ba_odBoxOk 2
      ⟨1145, 1147, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_121 :
    m9aba_05ba_odBoxOk 2
      ⟨1147, 1149, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_122 :
    m9aba_05ba_odBoxOk 2
      ⟨1149, 1151, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_123 :
    m9aba_05ba_odBoxOk 2
      ⟨1151, 1153, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_124 :
    m9aba_05ba_odBoxOk 2
      ⟨1153, 1155, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_125 :
    m9aba_05ba_odBoxOk 2
      ⟨1155, 1157, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_126 :
    m9aba_05ba_odBoxOk 2
      ⟨1157, 1159, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_127 :
    m9aba_05ba_odBoxOk 2
      ⟨1159, 1161, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_128 :
    m9aba_05ba_odBoxOk 2
      ⟨1161, 1163, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_129 :
    m9aba_05ba_odBoxOk 2
      ⟨1163, 1165, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_130 :
    m9aba_05ba_odBoxOk 2
      ⟨1165, 1167, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_131 :
    m9aba_05ba_odBoxOk 2
      ⟨1167, 1169, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_132 :
    m9aba_05ba_odBoxOk 2
      ⟨1169, 1171, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_133 :
    m9aba_05ba_odBoxOk 2
      ⟨1171, 1173, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_134 :
    m9aba_05ba_odBoxOk 2
      ⟨1173, 1175, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_135 :
    m9aba_05ba_odBoxOk 2
      ⟨1175, 1177, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_136 :
    m9aba_05ba_odBoxOk 2
      ⟨1177, 1179, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_137 :
    m9aba_05ba_odBoxOk 2
      ⟨1179, 1181, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_138 :
    m9aba_05ba_odBoxOk 2
      ⟨1181, 1183, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_139 :
    m9aba_05ba_odBoxOk 2
      ⟨1183, 1185, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_140 :
    m9aba_05ba_odBoxOk 2
      ⟨1185, 1187, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_141 :
    m9aba_05ba_odBoxOk 2
      ⟨1187, 1189, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_142 :
    m9aba_05ba_odBoxOk 2
      ⟨1189, 1191, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_143 :
    m9aba_05ba_odBoxOk 2
      ⟨1191, 1193, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_144 :
    m9aba_05ba_odBoxOk 2
      ⟨1193, 1195, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_145 :
    m9aba_05ba_odBoxOk 2
      ⟨1195, 1197, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_146 :
    m9aba_05ba_odBoxOk 2
      ⟨1197, 1199, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_147 :
    m9aba_05ba_odBoxOk 2
      ⟨1199, 1201, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_148 :
    m9aba_05ba_odBoxOk 2
      ⟨1201, 1203, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_149 :
    m9aba_05ba_odBoxOk 2
      ⟨1203, 1205, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_150 :
    m9aba_05ba_odBoxOk 2
      ⟨1205, 1207, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_151 :
    m9aba_05ba_odBoxOk 2
      ⟨1207, 1209, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_152 :
    m9aba_05ba_odBoxOk 2
      ⟨1209, 1211, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_153 :
    m9aba_05ba_odBoxOk 2
      ⟨1211, 1213, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_154 :
    m9aba_05ba_odBoxOk 2
      ⟨1213, 1217, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_155 :
    m9aba_05ba_odBoxOk 2
      ⟨1217, 1221, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_156 :
    m9aba_05ba_odBoxOk 2
      ⟨1221, 1225, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_157 :
    m9aba_05ba_odBoxOk 2
      ⟨1225, 1229, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_158 :
    m9aba_05ba_odBoxOk 2
      ⟨1229, 1233, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_159 :
    m9aba_05ba_odBoxOk 2
      ⟨1233, 1237, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_160 :
    m9aba_05ba_odBoxOk 2
      ⟨1237, 1241, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_161 :
    m9aba_05ba_odBoxOk 2
      ⟨1241, 1245, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_162 :
    m9aba_05ba_odBoxOk 2
      ⟨1245, 1249, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_163 :
    m9aba_05ba_odBoxOk 2
      ⟨1249, 1253, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_164 :
    m9aba_05ba_odBoxOk 2
      ⟨1253, 1257, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_165 :
    m9aba_05ba_odBoxOk 2
      ⟨1257, 1261, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_166 :
    m9aba_05ba_odBoxOk 2
      ⟨1261, 1265, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_167 :
    m9aba_05ba_odBoxOk 2
      ⟨1265, 1269, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_168 :
    m9aba_05ba_odBoxOk 2
      ⟨1269, 1273, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_169 :
    m9aba_05ba_odBoxOk 2
      ⟨1273, 1277, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_170 :
    m9aba_05ba_odBoxOk 2
      ⟨1277, 1281, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_171 :
    m9aba_05ba_odBoxOk 2
      ⟨1281, 1285, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_172 :
    m9aba_05ba_odBoxOk 2
      ⟨1285, 1289, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_173 :
    m9aba_05ba_odBoxOk 2
      ⟨1289, 1293, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_174 :
    m9aba_05ba_odBoxOk 2
      ⟨1293, 1297, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_175 :
    m9aba_05ba_odBoxOk 2
      ⟨1297, 1301, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_176 :
    m9aba_05ba_odBoxOk 2
      ⟨1301, 1305, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_177 :
    m9aba_05ba_odBoxOk 2
      ⟨1305, 1309, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_178 :
    m9aba_05ba_odBoxOk 2
      ⟨1309, 1313, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_179 :
    m9aba_05ba_odBoxOk 2
      ⟨1313, 1317, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_180 :
    m9aba_05ba_odBoxOk 2
      ⟨1317, 1321, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_181 :
    m9aba_05ba_odBoxOk 2
      ⟨1321, 1325, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_182 :
    m9aba_05ba_odBoxOk 2
      ⟨1325, 1329, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_183 :
    m9aba_05ba_odBoxOk 2
      ⟨1329, 1333, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_184 :
    m9aba_05ba_odBoxOk 2
      ⟨1333, 1337, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_185 :
    m9aba_05ba_odBoxOk 2
      ⟨1337, 1341, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_186 :
    m9aba_05ba_odBoxOk 2
      ⟨1341, 1345, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_187 :
    m9aba_05ba_odBoxOk 2
      ⟨1345, 1349, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_188 :
    m9aba_05ba_odBoxOk 2
      ⟨1349, 1353, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_189 :
    m9aba_05ba_odBoxOk 2
      ⟨1353, 1357, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_190 :
    m9aba_05ba_odBoxOk 2
      ⟨1357, 1361, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_191 :
    m9aba_05ba_odBoxOk 2
      ⟨1361, 1365, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_192 :
    m9aba_05ba_odBoxOk 2
      ⟨1365, 1369, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_193 :
    m9aba_05ba_odBoxOk 2
      ⟨1369, 1373, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_194 :
    m9aba_05ba_odBoxOk 2
      ⟨1373, 1381, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_195 :
    m9aba_05ba_odBoxOk 2
      ⟨1381, 1389, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_196 :
    m9aba_05ba_odBoxOk 2
      ⟨1389, 1397, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_197 :
    m9aba_05ba_odBoxOk 2
      ⟨1397, 1405, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_198 :
    m9aba_05ba_odBoxOk 2
      ⟨1405, 1413, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_199 :
    m9aba_05ba_odBoxOk 2
      ⟨1413, 1421, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_200 :
    m9aba_05ba_odBoxOk 2
      ⟨1421, 1429, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_201 :
    m9aba_05ba_odBoxOk 2
      ⟨1429, 1437, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_202 :
    m9aba_05ba_odBoxOk 2
      ⟨1437, 1445, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_203 :
    m9aba_05ba_odBoxOk 2
      ⟨1445, 1453, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_204 :
    m9aba_05ba_odBoxOk 2
      ⟨1453, 1461, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_205 :
    m9aba_05ba_odBoxOk 2
      ⟨1461, 1469, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_206 :
    m9aba_05ba_odBoxOk 2
      ⟨1469, 1477, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_207 :
    m9aba_05ba_odBoxOk 2
      ⟨1477, 1485, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_208 :
    m9aba_05ba_odBoxOk 2
      ⟨1485, 1493, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_209 :
    m9aba_05ba_odBoxOk 2
      ⟨1493, 1501, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_210 :
    m9aba_05ba_odBoxOk 2
      ⟨1501, 1509, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_211 :
    m9aba_05ba_odBoxOk 2
      ⟨1509, 1517, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_212 :
    m9aba_05ba_odBoxOk 2
      ⟨1517, 1525, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_213 :
    m9aba_05ba_odBoxOk 2
      ⟨1525, 1533, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_214 :
    m9aba_05ba_odBoxOk 2
      ⟨1533, 1541, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_215 :
    m9aba_05ba_odBoxOk 2
      ⟨1541, 1549, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_216 :
    m9aba_05ba_odBoxOk 2
      ⟨1549, 1557, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_217 :
    m9aba_05ba_odBoxOk 2
      ⟨1557, 1565, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_218 :
    m9aba_05ba_odBoxOk 2
      ⟨1565, 1573, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_219 :
    m9aba_05ba_odBoxOk 2
      ⟨1573, 1581, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_220 :
    m9aba_05ba_odBoxOk 2
      ⟨1581, 1589, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_221 :
    m9aba_05ba_odBoxOk 2
      ⟨1589, 1597, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_222 :
    m9aba_05ba_odBoxOk 2
      ⟨1597, 1605, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_223 :
    m9aba_05ba_odBoxOk 2
      ⟨1605, 1613, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_224 :
    m9aba_05ba_odBoxOk 2
      ⟨1613, 1621, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_225 :
    m9aba_05ba_odBoxOk 2
      ⟨1621, 1629, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_226 :
    m9aba_05ba_odBoxOk 2
      ⟨1629, 1637, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_227 :
    m9aba_05ba_odBoxOk 2
      ⟨1637, 1645, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_228 :
    m9aba_05ba_odBoxOk 2
      ⟨1645, 1653, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_229 :
    m9aba_05ba_odBoxOk 2
      ⟨1653, 1661, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_230 :
    m9aba_05ba_odBoxOk 2
      ⟨1661, 1669, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_231 :
    m9aba_05ba_odBoxOk 2
      ⟨1669, 1677, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_232 :
    m9aba_05ba_odBoxOk 2
      ⟨1677, 1685, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_233 :
    m9aba_05ba_odBoxOk 2
      ⟨1685, 1693, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_234 :
    m9aba_05ba_odBoxOk 2
      ⟨1693, 1701, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_235 :
    m9aba_05ba_odBoxOk 2
      ⟨1701, 1709, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_236 :
    m9aba_05ba_odBoxOk 2
      ⟨1709, 1717, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_237 :
    m9aba_05ba_odBoxOk 2
      ⟨1717, 1725, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_238 :
    m9aba_05ba_odBoxOk 2
      ⟨1725, 1733, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_239 :
    m9aba_05ba_odBoxOk 2
      ⟨1733, 1741, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_240 :
    m9aba_05ba_odBoxOk 2
      ⟨1741, 1749, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_241 :
    m9aba_05ba_odBoxOk 2
      ⟨1749, 1757, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_242 :
    m9aba_05ba_odBoxOk 2
      ⟨1757, 1765, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_243 :
    m9aba_05ba_odBoxOk 2
      ⟨1765, 1773, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_244 :
    m9aba_05ba_odBoxOk 2
      ⟨1773, 1781, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_245 :
    m9aba_05ba_odBoxOk 2
      ⟨1781, 1789, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_246 :
    m9aba_05ba_odBoxOk 2
      ⟨1789, 1797, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_247 :
    m9aba_05ba_odBoxOk 2
      ⟨1797, 1805, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_248 :
    m9aba_05ba_odBoxOk 2
      ⟨1805, 1813, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_249 :
    m9aba_05ba_odBoxOk 2
      ⟨1813, 1821, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_250 :
    m9aba_05ba_odBoxOk 2
      ⟨1821, 1829, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_251 :
    m9aba_05ba_odBoxOk 2
      ⟨1829, 1837, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_252 :
    m9aba_05ba_odBoxOk 2
      ⟨1837, 1845, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_253 :
    m9aba_05ba_odBoxOk 2
      ⟨1845, 1853, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_254 :
    m9aba_05ba_odBoxOk 2
      ⟨1853, 1861, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_255 :
    m9aba_05ba_odBoxOk 2
      ⟨1861, 1869, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_256 :
    m9aba_05ba_odBoxOk 2
      ⟨1869, 1877, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_257 :
    m9aba_05ba_odBoxOk 2
      ⟨1877, 1885, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_258 :
    m9aba_05ba_odBoxOk 2
      ⟨1885, 1893, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_259 :
    m9aba_05ba_odBoxOk 2
      ⟨1893, 1901, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_260 :
    m9aba_05ba_odBoxOk 2
      ⟨1901, 1909, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_261 :
    m9aba_05ba_odBoxOk 2
      ⟨1909, 1925, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_262 :
    m9aba_05ba_odBoxOk 2
      ⟨1925, 1941, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_263 :
    m9aba_05ba_odBoxOk 2
      ⟨1941, 1957, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_264 :
    m9aba_05ba_odBoxOk 2
      ⟨1957, 1973, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_265 :
    m9aba_05ba_odBoxOk 2
      ⟨1973, 1989, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_266 :
    m9aba_05ba_odBoxOk 2
      ⟨1989, 2005, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_267 :
    m9aba_05ba_odBoxOk 2
      ⟨2005, 2021, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_268 :
    m9aba_05ba_odBoxOk 2
      ⟨2021, 2037, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_269 :
    m9aba_05ba_odBoxOk 2
      ⟨2037, 2053, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_270 :
    m9aba_05ba_odBoxOk 2
      ⟨2053, 2069, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_271 :
    m9aba_05ba_odBoxOk 2
      ⟨2069, 2085, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_272 :
    m9aba_05ba_odBoxOk 2
      ⟨2085, 2101, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_273 :
    m9aba_05ba_odBoxOk 2
      ⟨2101, 2117, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_274 :
    m9aba_05ba_odBoxOk 2
      ⟨2117, 2133, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_275 :
    m9aba_05ba_odBoxOk 2
      ⟨2133, 2149, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_276 :
    m9aba_05ba_odBoxOk 2
      ⟨2149, 2165, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_277 :
    m9aba_05ba_odBoxOk 2
      ⟨2165, 2181, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_278 :
    m9aba_05ba_odBoxOk 2
      ⟨2181, 2197, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_279 :
    m9aba_05ba_odBoxOk 2
      ⟨2197, 2229, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_280 :
    m9aba_05ba_odBoxOk 2
      ⟨2229, 2261, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_281 :
    m9aba_05ba_odBoxOk 2
      ⟨2261, 2293, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_282 :
    m9aba_05ba_odBoxOk 2
      ⟨2293, 2325, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_283 :
    m9aba_05ba_odBoxOk 2
      ⟨2325, 2357, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_284 :
    m9aba_05ba_odBoxOk 2
      ⟨2357, 2389, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_285 :
    m9aba_05ba_odBoxOk 2
      ⟨2389, 2421, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_286 :
    m9aba_05ba_odBoxOk 2
      ⟨2421, 2453, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_287 :
    m9aba_05ba_odBoxOk 2
      ⟨2453, 2485, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_288 :
    m9aba_05ba_odBoxOk 2
      ⟨2485, 2517, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_289 :
    m9aba_05ba_odBoxOk 2
      ⟨2517, 2549, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_290 :
    m9aba_05ba_odBoxOk 2
      ⟨2549, 2581, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_291 :
    m9aba_05ba_odBoxOk 2
      ⟨2581, 2613, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_292 :
    m9aba_05ba_odBoxOk 2
      ⟨2613, 2645, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_293 :
    m9aba_05ba_odBoxOk 2
      ⟨2645, 2677, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_294 :
    m9aba_05ba_odBoxOk 2
      ⟨2677, 2709, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_295 :
    m9aba_05ba_odBoxOk 2
      ⟨2709, 2741, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_296 :
    m9aba_05ba_odBoxOk 2
      ⟨2741, 2773, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_297 :
    m9aba_05ba_odBoxOk 2
      ⟨2773, 2837, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_298 :
    m9aba_05ba_odBoxOk 2
      ⟨2837, 2901, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_299 :
    m9aba_05ba_odBoxOk 2
      ⟨2901, 2965, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_300 :
    m9aba_05ba_odBoxOk 2
      ⟨2965, 3029, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_301 :
    m9aba_05ba_odBoxOk 2
      ⟨3029, 3093, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_302 :
    m9aba_05ba_odBoxOk 2
      ⟨3093, 3157, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_303 :
    m9aba_05ba_odBoxOk 2
      ⟨3157, 3221, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_304 :
    m9aba_05ba_odBoxOk 2
      ⟨3221, 3285, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_305 :
    m9aba_05ba_odBoxOk 2
      ⟨3285, 3349, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_306 :
    m9aba_05ba_odBoxOk 2
      ⟨3349, 3413, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_307 :
    m9aba_05ba_odBoxOk 2
      ⟨3413, 3477, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_308 :
    m9aba_05ba_odBoxOk 2
      ⟨3477, 3541, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_309 :
    m9aba_05ba_odBoxOk 2
      ⟨3541, 3605, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_310 :
    m9aba_05ba_odBoxOk 2
      ⟨3605, 3669, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_311 :
    m9aba_05ba_odBoxOk 2
      ⟨3669, 3733, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_312 :
    m9aba_05ba_odBoxOk 2
      ⟨3733, 3797, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_313 :
    m9aba_05ba_odBoxOk 2
      ⟨3797, 3861, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_314 :
    m9aba_05ba_odBoxOk 2
      ⟨3861, 3925, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_315 :
    m9aba_05ba_odBoxOk 2
      ⟨3925, 4053, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_316 :
    m9aba_05ba_odBoxOk 2
      ⟨4053, 4181, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_317 :
    m9aba_05ba_odBoxOk 2
      ⟨4181, 4309, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_318 :
    m9aba_05ba_odBoxOk 2
      ⟨4309, 4437, 256, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_319 :
    m9aba_05ba_odBoxOk 2
      ⟨4437, 4565, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_320 :
    m9aba_05ba_odBoxOk 2
      ⟨4565, 4693, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_321 :
    m9aba_05ba_odBoxOk 2
      ⟨4693, 4821, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_322 :
    m9aba_05ba_odBoxOk 2
      ⟨4821, 4949, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_323 :
    m9aba_05ba_odBoxOk 2
      ⟨4949, 5077, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_324 :
    m9aba_05ba_odBoxOk 2
      ⟨5077, 5205, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_325 :
    m9aba_05ba_odBoxOk 2
      ⟨5205, 5333, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_326 :
    m9aba_05ba_odBoxOk 2
      ⟨5333, 5461, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_327 :
    m9aba_05ba_odBoxOk 2
      ⟨5461, 5589, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_328 :
    m9aba_05ba_odBoxOk 2
      ⟨5589, 5717, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_329 :
    m9aba_05ba_odBoxOk 2
      ⟨5717, 5845, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_330 :
    m9aba_05ba_odBoxOk 2
      ⟨5845, 5973, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_331 :
    m9aba_05ba_odBoxOk 2
      ⟨5973, 6101, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_332 :
    m9aba_05ba_odBoxOk 2
      ⟨6101, 6229, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_333 :
    m9aba_05ba_odBoxOk 2
      ⟨6229, 6485, 256, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_334 :
    m9aba_05ba_odBoxOk 2
      ⟨6485, 6741, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_335 :
    m9aba_05ba_odBoxOk 2
      ⟨6741, 6997, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_336 :
    m9aba_05ba_odBoxOk 2
      ⟨6997, 7253, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_337 :
    m9aba_05ba_odBoxOk 2
      ⟨7253, 7509, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_338 :
    m9aba_05ba_odBoxOk 2
      ⟨7509, 7765, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_339 :
    m9aba_05ba_odBoxOk 2
      ⟨7765, 8021, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_340 :
    m9aba_05ba_odBoxOk 2
      ⟨8021, 8277, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_341 :
    m9aba_05ba_odBoxOk 2
      ⟨8277, 8533, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_342 :
    m9aba_05ba_odBoxOk 2
      ⟨8533, 8789, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_343 :
    m9aba_05ba_odBoxOk 2
      ⟨8789, 9045, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_344 :
    m9aba_05ba_odBoxOk 2
      ⟨9045, 9301, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_345 :
    m9aba_05ba_odBoxOk 2
      ⟨9301, 9557, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_346 :
    m9aba_05ba_odBoxOk 2
      ⟨9557, 9813, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_347 :
    m9aba_05ba_odBoxOk 2
      ⟨9813, 10069, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_348 :
    m9aba_05ba_odBoxOk 2
      ⟨10069, 10325, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_349 :
    m9aba_05ba_odBoxOk 2
      ⟨10325, 10581, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_350 :
    m9aba_05ba_odBoxOk 2
      ⟨10581, 11093, 256, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_351 :
    m9aba_05ba_odBoxOk 2
      ⟨11093, 11605, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_352 :
    m9aba_05ba_odBoxOk 2
      ⟨23210, 23893, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_353 :
    m9aba_05ba_odBoxOk 2
      ⟨23893, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_05ba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05ba_pPos m9aba_05ba_pNeg m9aba_05ba_pPosCol m9aba_05ba_pNegCol
      16528 16544 43970 43995 32000 2
      48 1
      1027 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05ba_pPos m9aba_05ba_pNeg m9aba_05ba_pPosCol m9aba_05ba_pNegCol
      16528 16544 43970 43995 32000 2
      48 1
      3 1 (m9aba_05ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_59 <|
  hr
private theorem m9aba_05ba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05ba_pPos m9aba_05ba_pNeg m9aba_05ba_pPosCol m9aba_05ba_pNegCol
      16528 16544 43970 43995 32000 2
      48 1
      1145 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05ba_pPos m9aba_05ba_pNeg m9aba_05ba_pPosCol m9aba_05ba_pNegCol
      16528 16544 43970 43995 32000 2
      48 1
      1027 256 (m9aba_05ba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_119 <|
  hr
private theorem m9aba_05ba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05ba_pPos m9aba_05ba_pNeg m9aba_05ba_pPosCol m9aba_05ba_pNegCol
      16528 16544 43970 43995 32000 2
      48 1
      1317 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05ba_pPos m9aba_05ba_pNeg m9aba_05ba_pPosCol m9aba_05ba_pNegCol
      16528 16544 43970 43995 32000 2
      48 1
      1145 256 (m9aba_05ba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_179 <|
  hr
private theorem m9aba_05ba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05ba_pPos m9aba_05ba_pNeg m9aba_05ba_pPosCol m9aba_05ba_pNegCol
      16528 16544 43970 43995 32000 2
      48 1
      1741 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05ba_pPos m9aba_05ba_pNeg m9aba_05ba_pPosCol m9aba_05ba_pNegCol
      16528 16544 43970 43995 32000 2
      48 1
      1317 256 (m9aba_05ba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_239 <|
  hr
private theorem m9aba_05ba_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05ba_pPos m9aba_05ba_pNeg m9aba_05ba_pPosCol m9aba_05ba_pNegCol
      16528 16544 43970 43995 32000 2
      48 1
      2965 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05ba_pPos m9aba_05ba_pNeg m9aba_05ba_pPosCol m9aba_05ba_pNegCol
      16528 16544 43970 43995 32000 2
      48 1
      1741 256 (m9aba_05ba_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_299 <|
  hr
private theorem m9aba_05ba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05ba_pPos m9aba_05ba_pNeg m9aba_05ba_pPosCol m9aba_05ba_pNegCol
      16528 16544 43970 43995 32000 2
      48 1
      2965 256 m9aba_05ba_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_05ba_od2_353 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aba_05ba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_05ba_pPos m9aba_05ba_pNeg m9aba_05ba_pPosCol m9aba_05ba_pNegCol
      16528 16544 43970 43995 32000 2
      48 1
      3 1 m9aba_05ba_od2_boxes = true :=
  m9aba_05ba_od2_ok_s0 <|
  m9aba_05ba_od2_ok_s1 <|
  m9aba_05ba_od2_ok_s2 <|
  m9aba_05ba_od2_ok_s3 <|
  m9aba_05ba_od2_ok_s4 <|
  m9aba_05ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
