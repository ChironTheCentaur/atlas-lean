/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbabbCore

/-!
# Mixed Odd Chunk 2 for `[0.516875,0.517]x[1.400125,1.40025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9t09_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04bbabb_od2_0 :
    m9t09_04bbabb_odBoxOk 2
      ⟨48, 49, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_1 :
    m9t09_04bbabb_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_2 :
    m9t09_04bbabb_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_3 :
    m9t09_04bbabb_odBoxOk 2
      ⟨51, 52, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_4 :
    m9t09_04bbabb_odBoxOk 2
      ⟨52, 53, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_5 :
    m9t09_04bbabb_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_6 :
    m9t09_04bbabb_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_7 :
    m9t09_04bbabb_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_8 :
    m9t09_04bbabb_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_9 :
    m9t09_04bbabb_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_10 :
    m9t09_04bbabb_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_11 :
    m9t09_04bbabb_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_12 :
    m9t09_04bbabb_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_13 :
    m9t09_04bbabb_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_14 :
    m9t09_04bbabb_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_15 :
    m9t09_04bbabb_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_16 :
    m9t09_04bbabb_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_17 :
    m9t09_04bbabb_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_18 :
    m9t09_04bbabb_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_19 :
    m9t09_04bbabb_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_20 :
    m9t09_04bbabb_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_21 :
    m9t09_04bbabb_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_22 :
    m9t09_04bbabb_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_23 :
    m9t09_04bbabb_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_24 :
    m9t09_04bbabb_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_25 :
    m9t09_04bbabb_odBoxOk 2
      ⟨238, 239, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_26 :
    m9t09_04bbabb_odBoxOk 2
      ⟨239, 240, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_27 :
    m9t09_04bbabb_odBoxOk 2
      ⟨240, 241, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_28 :
    m9t09_04bbabb_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_29 :
    m9t09_04bbabb_odBoxOk 2
      ⟨242, 243, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_30 :
    m9t09_04bbabb_odBoxOk 2
      ⟨243, 244, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_31 :
    m9t09_04bbabb_odBoxOk 2
      ⟨244, 245, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_32 :
    m9t09_04bbabb_odBoxOk 2
      ⟨490, 491, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_33 :
    m9t09_04bbabb_odBoxOk 2
      ⟨491, 492, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_34 :
    m9t09_04bbabb_odBoxOk 2
      ⟨492, 493, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_35 :
    m9t09_04bbabb_odBoxOk 2
      ⟨493, 494, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_36 :
    m9t09_04bbabb_odBoxOk 2
      ⟨494, 495, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_37 :
    m9t09_04bbabb_odBoxOk 2
      ⟨495, 496, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_38 :
    m9t09_04bbabb_odBoxOk 2
      ⟨496, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_39 :
    m9t09_04bbabb_odBoxOk 2
      ⟨497, 498, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_40 :
    m9t09_04bbabb_odBoxOk 2
      ⟨498, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_41 :
    m9t09_04bbabb_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_42 :
    m9t09_04bbabb_odBoxOk 2
      ⟨500, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_43 :
    m9t09_04bbabb_odBoxOk 2
      ⟨501, 502, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_44 :
    m9t09_04bbabb_odBoxOk 2
      ⟨502, 503, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_45 :
    m9t09_04bbabb_odBoxOk 2
      ⟨503, 504, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_46 :
    m9t09_04bbabb_odBoxOk 2
      ⟨504, 505, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_47 :
    m9t09_04bbabb_odBoxOk 2
      ⟨505, 506, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_48 :
    m9t09_04bbabb_odBoxOk 2
      ⟨506, 507, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_49 :
    m9t09_04bbabb_odBoxOk 2
      ⟨507, 508, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_50 :
    m9t09_04bbabb_odBoxOk 2
      ⟨508, 509, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_51 :
    m9t09_04bbabb_odBoxOk 2
      ⟨509, 510, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_52 :
    m9t09_04bbabb_odBoxOk 2
      ⟨510, 511, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_53 :
    m9t09_04bbabb_odBoxOk 2
      ⟨511, 512, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_54 :
    m9t09_04bbabb_odBoxOk 2
      ⟨512, 513, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_55 :
    m9t09_04bbabb_odBoxOk 2
      ⟨513, 514, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_56 :
    m9t09_04bbabb_odBoxOk 2
      ⟨514, 515, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_57 :
    m9t09_04bbabb_odBoxOk 2
      ⟨515, 516, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_58 :
    m9t09_04bbabb_odBoxOk 2
      ⟨516, 517, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_59 :
    m9t09_04bbabb_odBoxOk 2
      ⟨517, 518, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_60 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1036, 1037, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_61 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1037, 1038, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_62 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1038, 1039, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_63 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1039, 1040, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_64 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1040, 1041, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_65 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1041, 1042, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_66 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1042, 1043, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_67 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1043, 1044, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_68 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1044, 1045, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_69 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1045, 1046, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_70 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1046, 1047, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_71 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1047, 1048, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_72 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1048, 1049, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_73 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1049, 1050, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_74 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1050, 1051, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_75 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1051, 1052, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_76 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1052, 1053, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_77 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1053, 1054, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_78 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1054, 1055, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_79 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1055, 1056, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_80 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1056, 1057, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_81 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1057, 1058, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_82 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1058, 1059, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_83 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1059, 1060, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_84 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1060, 1061, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_85 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1061, 1062, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_86 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1062, 1063, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_87 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1063, 1064, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_88 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1064, 1065, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_89 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1065, 1067, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_90 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1067, 1069, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_91 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1069, 1071, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_92 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1071, 1073, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_93 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1073, 1075, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_94 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1075, 1077, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_95 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1077, 1079, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_96 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1079, 1081, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_97 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1081, 1083, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_98 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1083, 1085, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_99 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1085, 1087, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_100 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1087, 1089, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_101 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1089, 1091, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_102 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1091, 1093, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_103 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1093, 1095, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_104 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1095, 1097, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_105 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1097, 1099, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_106 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1099, 1101, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_107 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1101, 1103, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_108 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1103, 1105, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_109 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1105, 1107, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_110 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1107, 1109, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_111 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1109, 1111, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_112 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1111, 1113, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_113 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1113, 1115, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_114 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1115, 1117, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_115 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1117, 1119, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_116 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1119, 1121, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_117 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1121, 1123, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_118 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1123, 1125, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_119 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1125, 1127, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_120 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1127, 1129, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_121 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1129, 1131, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_122 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1131, 1133, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_123 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1133, 1135, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_124 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1135, 1137, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_125 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1137, 1139, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_126 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1139, 1141, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_127 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1141, 1143, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_128 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1143, 1145, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_129 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1145, 1147, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_130 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1147, 1149, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_131 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1149, 1151, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_132 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1151, 1153, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_133 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1153, 1155, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_134 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1155, 1157, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_135 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1157, 1159, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_136 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1159, 1161, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_137 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1161, 1163, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_138 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1163, 1165, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_139 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1165, 1167, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_140 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1167, 1169, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_141 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1169, 1171, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_142 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1171, 1173, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_143 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1173, 1175, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_144 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1175, 1177, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_145 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1177, 1179, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_146 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1179, 1181, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_147 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1181, 1183, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_148 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1183, 1185, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_149 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1185, 1187, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_150 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1187, 1189, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_151 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1189, 1191, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_152 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1191, 1193, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_153 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1193, 1195, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_154 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1195, 1197, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_155 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1197, 1199, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_156 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1199, 1201, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_157 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1201, 1203, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_158 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1203, 1205, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_159 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1205, 1207, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_160 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1207, 1209, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_161 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1209, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_162 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1211, 1213, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_163 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1213, 1215, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_164 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1215, 1217, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_165 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1217, 1219, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_166 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1219, 1221, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_167 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1221, 1223, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_168 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1223, 1225, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_169 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1225, 1227, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_170 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1227, 1229, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_171 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1229, 1231, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_172 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1231, 1233, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_173 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1233, 1235, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_174 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1235, 1237, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_175 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1237, 1239, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_176 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1239, 1241, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_177 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1241, 1243, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_178 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1243, 1245, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_179 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1245, 1247, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_180 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1247, 1249, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_181 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1249, 1251, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_182 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1251, 1253, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_183 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1253, 1255, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_184 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1255, 1257, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_185 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1257, 1259, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_186 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1259, 1261, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_187 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1261, 1263, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_188 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1263, 1265, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_189 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1265, 1267, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_190 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1267, 1269, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_191 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1269, 1271, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_192 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1271, 1273, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_193 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1273, 1275, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_194 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1275, 1277, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_195 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1277, 1279, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_196 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1279, 1281, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_197 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1281, 1283, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_198 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1283, 1287, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_199 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1287, 1291, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_200 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1291, 1295, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_201 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1295, 1299, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_202 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1299, 1303, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_203 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1303, 1307, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_204 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1307, 1311, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_205 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1311, 1315, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_206 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1315, 1319, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_207 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1319, 1323, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_208 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1323, 1327, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_209 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1327, 1331, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_210 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1331, 1335, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_211 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1335, 1339, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_212 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1339, 1343, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_213 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1343, 1347, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_214 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1347, 1351, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_215 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1351, 1355, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_216 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1355, 1359, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_217 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1359, 1363, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_218 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1363, 1367, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_219 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1367, 1371, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_220 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1371, 1375, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_221 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1375, 1379, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_222 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1379, 1383, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_223 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1383, 1387, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_224 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1387, 1391, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_225 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1391, 1395, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_226 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1395, 1399, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_227 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1399, 1403, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_228 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1403, 1407, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_229 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1407, 1411, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_230 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1411, 1415, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_231 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1415, 1419, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_232 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1419, 1423, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_233 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1423, 1427, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_234 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1427, 1431, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_235 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1431, 1435, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_236 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1435, 1439, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_237 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1439, 1443, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_238 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1443, 1447, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_239 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1447, 1451, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_240 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1451, 1455, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_241 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1455, 1459, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_242 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1459, 1463, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_243 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1463, 1471, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_244 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1471, 1479, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_245 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1479, 1487, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_246 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1487, 1495, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_247 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1495, 1503, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_248 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1503, 1511, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_249 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1511, 1519, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_250 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1519, 1527, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_251 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1527, 1535, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_252 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1535, 1543, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_253 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1543, 1551, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_254 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1551, 1559, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_255 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1559, 1567, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_256 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1567, 1575, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_257 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1575, 1583, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_258 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1583, 1591, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_259 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1591, 1599, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_260 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1599, 1607, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_261 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1607, 1615, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_262 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1615, 1623, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_263 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1623, 1631, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_264 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1631, 1639, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_265 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1639, 1647, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_266 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1647, 1655, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_267 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1655, 1663, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_268 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1663, 1671, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_269 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1671, 1679, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_270 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1679, 1687, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_271 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1687, 1695, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_272 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1695, 1703, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_273 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1703, 1711, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_274 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1711, 1719, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_275 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1719, 1727, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_276 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1727, 1735, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_277 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1735, 1743, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_278 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1743, 1751, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_279 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1751, 1759, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_280 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1759, 1767, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_281 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1767, 1775, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_282 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1775, 1783, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_283 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1783, 1791, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_284 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1791, 1799, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_285 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1799, 1807, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_286 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1807, 1815, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_287 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1815, 1823, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_288 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1823, 1831, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_289 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1831, 1839, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_290 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1839, 1847, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_291 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1847, 1855, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_292 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1855, 1863, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_293 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1863, 1871, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_294 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1871, 1879, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_295 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1879, 1887, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_296 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1887, 1895, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_297 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1895, 1903, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_298 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1903, 1911, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_299 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1911, 1919, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_300 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1919, 1927, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_301 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1927, 1943, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_302 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1943, 1959, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_303 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1959, 1975, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_304 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1975, 1991, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_305 :
    m9t09_04bbabb_odBoxOk 2
      ⟨1991, 2007, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_306 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2007, 2023, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_307 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2023, 2039, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_308 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2039, 2055, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_309 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2055, 2071, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_310 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2071, 2087, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_311 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2087, 2103, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_312 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2103, 2119, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_313 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2119, 2135, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_314 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2135, 2151, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_315 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2151, 2167, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_316 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2167, 2183, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_317 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2183, 2199, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_318 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2199, 2215, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_319 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2215, 2231, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_320 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2231, 2247, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_321 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2247, 2263, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_322 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2263, 2279, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_323 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2279, 2311, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_324 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2311, 2343, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_325 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2343, 2375, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_326 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2375, 2407, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_327 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2407, 2439, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_328 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2439, 2471, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_329 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2471, 2503, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_330 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2503, 2535, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_331 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2535, 2567, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_332 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2567, 2599, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_333 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2599, 2631, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_334 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2631, 2663, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_335 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2663, 2695, 256, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_336 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2695, 2727, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_337 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2727, 2759, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_338 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2759, 2791, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_339 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2791, 2823, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_340 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2823, 2855, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_341 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2855, 2919, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_342 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2919, 2983, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_343 :
    m9t09_04bbabb_odBoxOk 2
      ⟨2983, 3047, 256, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_344 :
    m9t09_04bbabb_odBoxOk 2
      ⟨3047, 3111, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_345 :
    m9t09_04bbabb_odBoxOk 2
      ⟨3111, 3175, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_346 :
    m9t09_04bbabb_odBoxOk 2
      ⟨3175, 3239, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_347 :
    m9t09_04bbabb_odBoxOk 2
      ⟨3239, 3303, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_348 :
    m9t09_04bbabb_odBoxOk 2
      ⟨3303, 3367, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_349 :
    m9t09_04bbabb_odBoxOk 2
      ⟨3367, 3431, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_350 :
    m9t09_04bbabb_odBoxOk 2
      ⟨3431, 3495, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_351 :
    m9t09_04bbabb_odBoxOk 2
      ⟨3495, 3559, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_352 :
    m9t09_04bbabb_odBoxOk 2
      ⟨3559, 3623, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_353 :
    m9t09_04bbabb_odBoxOk 2
      ⟨3623, 3687, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_354 :
    m9t09_04bbabb_odBoxOk 2
      ⟨3687, 3751, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_355 :
    m9t09_04bbabb_odBoxOk 2
      ⟨3751, 3815, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_356 :
    m9t09_04bbabb_odBoxOk 2
      ⟨3815, 3879, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_357 :
    m9t09_04bbabb_odBoxOk 2
      ⟨3879, 4007, 256, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_358 :
    m9t09_04bbabb_odBoxOk 2
      ⟨4007, 4135, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_359 :
    m9t09_04bbabb_odBoxOk 2
      ⟨4135, 4263, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_360 :
    m9t09_04bbabb_odBoxOk 2
      ⟨4263, 4391, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_361 :
    m9t09_04bbabb_odBoxOk 2
      ⟨4391, 4519, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_362 :
    m9t09_04bbabb_odBoxOk 2
      ⟨4519, 4647, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_363 :
    m9t09_04bbabb_odBoxOk 2
      ⟨4647, 4775, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_364 :
    m9t09_04bbabb_odBoxOk 2
      ⟨4775, 4903, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_365 :
    m9t09_04bbabb_odBoxOk 2
      ⟨4903, 5031, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_366 :
    m9t09_04bbabb_odBoxOk 2
      ⟨5031, 5159, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_367 :
    m9t09_04bbabb_odBoxOk 2
      ⟨5159, 5287, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_368 :
    m9t09_04bbabb_odBoxOk 2
      ⟨5287, 5415, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_369 :
    m9t09_04bbabb_odBoxOk 2
      ⟨5415, 5543, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_370 :
    m9t09_04bbabb_odBoxOk 2
      ⟨5543, 5671, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_371 :
    m9t09_04bbabb_odBoxOk 2
      ⟨5671, 5799, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_372 :
    m9t09_04bbabb_odBoxOk 2
      ⟨5799, 5927, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_373 :
    m9t09_04bbabb_odBoxOk 2
      ⟨5927, 6183, 256, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_374 :
    m9t09_04bbabb_odBoxOk 2
      ⟨6183, 6439, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_375 :
    m9t09_04bbabb_odBoxOk 2
      ⟨6439, 6695, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_376 :
    m9t09_04bbabb_odBoxOk 2
      ⟨6695, 6951, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_377 :
    m9t09_04bbabb_odBoxOk 2
      ⟨6951, 7207, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_378 :
    m9t09_04bbabb_odBoxOk 2
      ⟨7207, 7463, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_379 :
    m9t09_04bbabb_odBoxOk 2
      ⟨7463, 7719, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_380 :
    m9t09_04bbabb_odBoxOk 2
      ⟨7719, 7975, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_381 :
    m9t09_04bbabb_odBoxOk 2
      ⟨7975, 8231, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_382 :
    m9t09_04bbabb_odBoxOk 2
      ⟨8231, 8487, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_383 :
    m9t09_04bbabb_odBoxOk 2
      ⟨8487, 8743, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_384 :
    m9t09_04bbabb_odBoxOk 2
      ⟨8743, 8999, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_385 :
    m9t09_04bbabb_odBoxOk 2
      ⟨8999, 9255, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_386 :
    m9t09_04bbabb_odBoxOk 2
      ⟨9255, 9511, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_387 :
    m9t09_04bbabb_odBoxOk 2
      ⟨9511, 9767, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_388 :
    m9t09_04bbabb_odBoxOk 2
      ⟨9767, 10279, 256, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_389 :
    m9t09_04bbabb_odBoxOk 2
      ⟨10279, 10791, 256, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_390 :
    m9t09_04bbabb_odBoxOk 2
      ⟨10791, 11303, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_391 :
    m9t09_04bbabb_odBoxOk 2
      ⟨22606, 23591, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_392 :
    m9t09_04bbabb_odBoxOk 2
      ⟨23591, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbabb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 2
      48 1
      518 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 2
      48 1
      3 1 (m9t09_04bbabb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_59 <|
  hr
private theorem m9t09_04bbabb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 2
      48 1
      1127 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 2
      48 1
      518 128 (m9t09_04bbabb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_119 <|
  hr
private theorem m9t09_04bbabb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 2
      48 1
      1247 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 2
      48 1
      1127 256 (m9t09_04bbabb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_179 <|
  hr
private theorem m9t09_04bbabb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 2
      48 1
      1451 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 2
      48 1
      1247 256 (m9t09_04bbabb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_239 <|
  hr
private theorem m9t09_04bbabb_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 2
      48 1
      1919 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 2
      48 1
      1451 256 (m9t09_04bbabb_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_299 <|
  hr
private theorem m9t09_04bbabb_od2_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 2
      48 1
      4263 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 2
      48 1
      1919 256 (m9t09_04bbabb_od2_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_359 <|
  hr
private theorem m9t09_04bbabb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 2
      48 1
      4263 256 m9t09_04bbabb_od2_boxes_c6 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_374 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_375 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_376 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_377 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_378 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_379 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_380 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_381 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_382 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_383 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_384 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_385 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_386 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_387 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_388 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_389 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_390 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_391 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbabb_od2_392 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t09_04bbabb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbabb_pPos m9t09_04bbabb_pNeg m9t09_04bbabb_pPosCol m9t09_04bbabb_pNegCol
      4135 4136 11201 11202 8000 2
      48 1
      3 1 m9t09_04bbabb_od2_boxes = true :=
  m9t09_04bbabb_od2_ok_s0 <|
  m9t09_04bbabb_od2_ok_s1 <|
  m9t09_04bbabb_od2_ok_s2 <|
  m9t09_04bbabb_od2_ok_s3 <|
  m9t09_04bbabb_od2_ok_s4 <|
  m9t09_04bbabb_od2_ok_s5 <|
  m9t09_04bbabb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
