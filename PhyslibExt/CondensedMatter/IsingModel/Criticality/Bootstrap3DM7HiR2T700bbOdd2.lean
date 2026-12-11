/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T700bbCore

/-!
# Mixed Odd Chunk 2 for `[0.514625,0.515]x[1.373875,1.3745]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7hr2t7_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2t7_00bb_od2_0 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_1 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_2 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_3 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_4 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨52, 53, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_5 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨106, 107, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_6 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_7 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_8 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨109, 110, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_9 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_10 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_11 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨224, 225, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_12 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨225, 226, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_13 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨226, 227, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_14 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨227, 228, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_15 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨228, 229, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_16 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨229, 230, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_17 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨460, 461, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_18 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨461, 462, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_19 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨462, 463, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_20 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨463, 464, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_21 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨464, 465, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_22 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨465, 466, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_23 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨466, 467, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_24 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨467, 468, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_25 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨468, 469, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_26 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨469, 470, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_27 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨470, 471, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_28 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨471, 472, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_29 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨472, 473, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_30 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨473, 474, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_31 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨474, 475, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_32 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨950, 951, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_33 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨951, 952, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_34 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨952, 953, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_35 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨953, 954, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_36 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨954, 955, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_37 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨955, 956, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_38 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨956, 957, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_39 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨957, 958, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_40 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨958, 959, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_41 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨959, 960, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_42 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨960, 961, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_43 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨961, 962, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_44 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨962, 963, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_45 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨963, 964, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_46 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨964, 965, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_47 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨965, 966, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_48 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨966, 967, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_49 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨967, 968, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_50 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨968, 969, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_51 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨969, 970, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_52 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨970, 971, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_53 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨971, 972, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_54 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨972, 973, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_55 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨973, 974, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_56 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨974, 975, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_57 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨975, 976, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_58 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨976, 977, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_59 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨977, 978, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_60 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨978, 979, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_61 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨979, 981, 256, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_62 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨981, 983, 256, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_63 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨983, 985, 256, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_64 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨985, 987, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_65 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨987, 989, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_66 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨989, 991, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_67 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨991, 993, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_68 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨993, 995, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_69 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨995, 997, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_70 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨997, 999, 256, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_71 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨999, 1001, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_72 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1001, 1003, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_73 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1003, 1005, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_74 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1005, 1007, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_75 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1007, 1009, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_76 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1009, 1011, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_77 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1011, 1013, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_78 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1013, 1015, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_79 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1015, 1017, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_80 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1017, 1019, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_81 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1019, 1021, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_82 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1021, 1023, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_83 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1023, 1025, 256, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_84 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1025, 1027, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_85 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1027, 1029, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_86 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1029, 1031, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_87 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1031, 1033, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_88 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1033, 1035, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_89 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1035, 1037, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_90 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1037, 1039, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_91 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1039, 1041, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_92 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1041, 1043, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_93 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1043, 1045, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_94 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1045, 1047, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_95 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1047, 1051, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_96 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1051, 1055, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_97 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1055, 1059, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_98 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1059, 1063, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_99 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1063, 1067, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_100 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1067, 1071, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_101 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1071, 1075, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_102 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1075, 1079, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_103 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1079, 1083, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_104 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1083, 1087, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_105 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1087, 1091, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_106 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1091, 1095, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_107 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1095, 1099, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_108 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1099, 1103, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_109 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1103, 1107, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_110 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1107, 1111, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_111 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1111, 1115, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_112 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1115, 1119, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_113 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1119, 1123, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_114 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1123, 1127, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_115 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1127, 1131, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_116 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1131, 1135, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_117 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1135, 1139, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_118 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1139, 1143, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_119 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1143, 1147, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_120 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1147, 1151, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_121 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1151, 1155, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_122 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1155, 1159, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_123 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1159, 1163, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_124 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1163, 1167, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_125 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1167, 1171, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_126 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1171, 1175, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_127 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1175, 1179, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_128 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1179, 1183, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_129 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1183, 1187, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_130 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1187, 1191, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_131 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1191, 1195, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_132 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1195, 1199, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_133 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1199, 1203, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_134 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1203, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_135 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1211, 1219, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_136 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1219, 1227, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_137 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1227, 1235, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_138 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1235, 1243, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_139 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1243, 1251, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_140 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1251, 1259, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_141 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1259, 1267, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_142 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1267, 1275, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_143 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1275, 1283, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_144 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1283, 1291, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_145 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1291, 1299, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_146 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1299, 1307, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_147 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1307, 1315, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_148 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1315, 1323, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_149 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1323, 1331, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_150 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1331, 1339, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_151 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1339, 1347, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_152 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1347, 1355, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_153 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1355, 1363, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_154 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1363, 1371, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_155 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1371, 1379, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_156 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1379, 1387, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_157 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1387, 1395, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_158 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1395, 1403, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_159 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1403, 1411, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_160 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1411, 1419, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_161 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1419, 1427, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_162 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1427, 1435, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_163 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1435, 1443, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_164 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1443, 1451, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_165 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1451, 1459, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_166 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1459, 1467, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_167 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1467, 1475, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_168 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1475, 1483, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_169 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1483, 1491, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_170 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1491, 1499, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_171 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1499, 1507, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_172 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1507, 1515, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_173 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1515, 1523, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_174 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1523, 1531, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_175 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1531, 1539, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_176 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1539, 1547, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_177 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1547, 1555, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_178 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1555, 1563, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_179 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1563, 1571, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_180 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1571, 1579, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_181 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1579, 1587, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_182 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1587, 1595, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_183 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1595, 1603, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_184 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1603, 1611, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_185 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1611, 1619, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_186 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1619, 1627, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_187 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1627, 1635, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_188 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1635, 1643, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_189 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1643, 1651, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_190 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1651, 1659, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_191 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1659, 1667, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_192 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1667, 1675, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_193 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1675, 1683, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_194 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1683, 1691, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_195 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1691, 1699, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_196 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1699, 1707, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_197 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1707, 1715, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_198 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1715, 1723, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_199 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1723, 1731, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_200 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1731, 1739, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_201 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1739, 1747, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_202 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1747, 1755, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_203 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1755, 1763, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_204 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1763, 1771, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_205 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1771, 1779, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_206 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1779, 1787, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_207 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1787, 1795, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_208 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1795, 1803, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_209 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1803, 1811, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_210 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1811, 1819, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_211 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1819, 1827, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_212 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1827, 1835, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_213 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1835, 1843, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_214 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1843, 1851, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_215 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1851, 1859, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_216 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1859, 1867, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_217 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1867, 1875, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_218 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1875, 1883, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_219 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1883, 1891, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_220 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1891, 1899, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_221 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1899, 1907, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_222 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1907, 1915, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_223 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1915, 1931, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_224 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1931, 1947, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_225 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1947, 1963, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_226 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1963, 1979, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_227 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1979, 1995, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_228 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨1995, 2011, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_229 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2011, 2027, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_230 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2027, 2043, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_231 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2043, 2059, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_232 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2059, 2075, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_233 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2075, 2091, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_234 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2091, 2107, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_235 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2107, 2123, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_236 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2123, 2139, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_237 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2139, 2155, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_238 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2155, 2187, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_239 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2187, 2219, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_240 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2219, 2251, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_241 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2251, 2283, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_242 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2283, 2315, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_243 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2315, 2347, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_244 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2347, 2379, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_245 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2379, 2411, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_246 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2411, 2443, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_247 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2443, 2475, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_248 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2475, 2507, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_249 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2507, 2539, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_250 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2539, 2571, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_251 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2571, 2635, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_252 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2635, 2699, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_253 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2699, 2763, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_254 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2763, 2827, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_255 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2827, 2891, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_256 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2891, 2955, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_257 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨2955, 3019, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_258 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨3019, 3083, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_259 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨3083, 3147, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_260 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨3147, 3211, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_261 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨3211, 3275, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_262 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨3275, 3339, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_263 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨3339, 3467, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_264 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨3467, 3595, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_265 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨3595, 3723, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_266 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨3723, 3851, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_267 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨3851, 3979, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_268 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨3979, 4107, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_269 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨4107, 4235, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_270 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨4235, 4363, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_271 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨4363, 4491, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_272 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨4491, 4619, 256, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_273 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨4619, 4875, 256, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_274 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨4875, 5131, 256, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_275 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨5131, 5387, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_276 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨5387, 5643, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_277 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨5643, 5899, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_278 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨5899, 6155, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_279 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨6155, 6411, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_280 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨6411, 6667, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_281 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨6667, 6923, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_282 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨6923, 7179, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_283 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨7179, 7691, 256, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_284 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨7691, 8203, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_285 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨8203, 8715, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_286 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨8715, 9227, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_287 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨9227, 9739, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_288 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨9739, 10251, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_289 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨10251, 10763, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_290 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨10763, 11275, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_291 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨22550, 23563, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_292 :
    m7hr2t7_00bb_odBoxOk 2
      ⟨23563, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 2
      48 1
      978 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 2
      48 1
      3 1 (m7hr2t7_00bb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_59 <|
  hr
private theorem m7hr2t7_00bb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 2
      48 1
      1147 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 2
      48 1
      978 256 (m7hr2t7_00bb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_119 <|
  hr
private theorem m7hr2t7_00bb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 2
      48 1
      1571 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 2
      48 1
      1147 256 (m7hr2t7_00bb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_179 <|
  hr
private theorem m7hr2t7_00bb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 2
      48 1
      2219 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 2
      48 1
      1571 256 (m7hr2t7_00bb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_239 <|
  hr
private theorem m7hr2t7_00bb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 2
      48 1
      2219 256 m7hr2t7_00bb_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od2_292 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr2t7_00bb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 2
      48 1
      3 1 m7hr2t7_00bb_od2_boxes = true :=
  m7hr2t7_00bb_od2_ok_s0 <|
  m7hr2t7_00bb_od2_ok_s1 <|
  m7hr2t7_00bb_od2_ok_s2 <|
  m7hr2t7_00bb_od2_ok_s3 <|
  m7hr2t7_00bb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
