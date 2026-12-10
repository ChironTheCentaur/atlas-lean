/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abaCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.515]x[1.35375,1.354688]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7bbco_00aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00aba_od2_0 :
    m7bbco_00aba_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_1 :
    m7bbco_00aba_odBoxOk 2
      ⟨49, 50, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_2 :
    m7bbco_00aba_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_3 :
    m7bbco_00aba_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_4 :
    m7bbco_00aba_odBoxOk 2
      ⟨52, 53, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_5 :
    m7bbco_00aba_odBoxOk 2
      ⟨53, 54, 16, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_6 :
    m7bbco_00aba_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_7 :
    m7bbco_00aba_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_8 :
    m7bbco_00aba_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_9 :
    m7bbco_00aba_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_10 :
    m7bbco_00aba_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_11 :
    m7bbco_00aba_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_12 :
    m7bbco_00aba_odBoxOk 2
      ⟨226, 227, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_13 :
    m7bbco_00aba_odBoxOk 2
      ⟨227, 228, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_14 :
    m7bbco_00aba_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_15 :
    m7bbco_00aba_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_16 :
    m7bbco_00aba_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_17 :
    m7bbco_00aba_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_18 :
    m7bbco_00aba_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_19 :
    m7bbco_00aba_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_20 :
    m7bbco_00aba_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_21 :
    m7bbco_00aba_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_22 :
    m7bbco_00aba_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_23 :
    m7bbco_00aba_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_24 :
    m7bbco_00aba_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_25 :
    m7bbco_00aba_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_26 :
    m7bbco_00aba_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_27 :
    m7bbco_00aba_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_28 :
    m7bbco_00aba_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_29 :
    m7bbco_00aba_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_30 :
    m7bbco_00aba_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_31 :
    m7bbco_00aba_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_32 :
    m7bbco_00aba_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_33 :
    m7bbco_00aba_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_34 :
    m7bbco_00aba_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_35 :
    m7bbco_00aba_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_36 :
    m7bbco_00aba_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_37 :
    m7bbco_00aba_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_38 :
    m7bbco_00aba_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_39 :
    m7bbco_00aba_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_40 :
    m7bbco_00aba_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_41 :
    m7bbco_00aba_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_42 :
    m7bbco_00aba_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_43 :
    m7bbco_00aba_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_44 :
    m7bbco_00aba_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_45 :
    m7bbco_00aba_odBoxOk 2
      ⟨259, 260, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_46 :
    m7bbco_00aba_odBoxOk 2
      ⟨260, 261, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_47 :
    m7bbco_00aba_odBoxOk 2
      ⟨261, 262, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_48 :
    m7bbco_00aba_odBoxOk 2
      ⟨262, 263, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_49 :
    m7bbco_00aba_odBoxOk 2
      ⟨263, 264, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_50 :
    m7bbco_00aba_odBoxOk 2
      ⟨264, 265, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_51 :
    m7bbco_00aba_odBoxOk 2
      ⟨265, 266, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_52 :
    m7bbco_00aba_odBoxOk 2
      ⟨532, 533, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_53 :
    m7bbco_00aba_odBoxOk 2
      ⟨533, 534, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_54 :
    m7bbco_00aba_odBoxOk 2
      ⟨534, 535, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_55 :
    m7bbco_00aba_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_56 :
    m7bbco_00aba_odBoxOk 2
      ⟨536, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_57 :
    m7bbco_00aba_odBoxOk 2
      ⟨537, 538, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_58 :
    m7bbco_00aba_odBoxOk 2
      ⟨538, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_59 :
    m7bbco_00aba_odBoxOk 2
      ⟨539, 540, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_60 :
    m7bbco_00aba_odBoxOk 2
      ⟨540, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_61 :
    m7bbco_00aba_odBoxOk 2
      ⟨541, 542, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_62 :
    m7bbco_00aba_odBoxOk 2
      ⟨542, 543, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_63 :
    m7bbco_00aba_odBoxOk 2
      ⟨543, 544, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_64 :
    m7bbco_00aba_odBoxOk 2
      ⟨544, 545, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_65 :
    m7bbco_00aba_odBoxOk 2
      ⟨545, 546, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_66 :
    m7bbco_00aba_odBoxOk 2
      ⟨546, 547, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_67 :
    m7bbco_00aba_odBoxOk 2
      ⟨547, 548, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_68 :
    m7bbco_00aba_odBoxOk 2
      ⟨1096, 1097, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_69 :
    m7bbco_00aba_odBoxOk 2
      ⟨1097, 1098, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_70 :
    m7bbco_00aba_odBoxOk 2
      ⟨1098, 1099, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_71 :
    m7bbco_00aba_odBoxOk 2
      ⟨1099, 1100, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_72 :
    m7bbco_00aba_odBoxOk 2
      ⟨1100, 1101, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_73 :
    m7bbco_00aba_odBoxOk 2
      ⟨1101, 1102, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_74 :
    m7bbco_00aba_odBoxOk 2
      ⟨1102, 1103, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_75 :
    m7bbco_00aba_odBoxOk 2
      ⟨1103, 1104, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_76 :
    m7bbco_00aba_odBoxOk 2
      ⟨1104, 1105, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_77 :
    m7bbco_00aba_odBoxOk 2
      ⟨1105, 1106, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_78 :
    m7bbco_00aba_odBoxOk 2
      ⟨1106, 1107, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_79 :
    m7bbco_00aba_odBoxOk 2
      ⟨1107, 1108, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_80 :
    m7bbco_00aba_odBoxOk 2
      ⟨1108, 1109, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_81 :
    m7bbco_00aba_odBoxOk 2
      ⟨1109, 1110, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_82 :
    m7bbco_00aba_odBoxOk 2
      ⟨1110, 1111, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_83 :
    m7bbco_00aba_odBoxOk 2
      ⟨1111, 1112, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_84 :
    m7bbco_00aba_odBoxOk 2
      ⟨1112, 1113, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_85 :
    m7bbco_00aba_odBoxOk 2
      ⟨1113, 1114, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_86 :
    m7bbco_00aba_odBoxOk 2
      ⟨1114, 1115, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_87 :
    m7bbco_00aba_odBoxOk 2
      ⟨1115, 1116, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_88 :
    m7bbco_00aba_odBoxOk 2
      ⟨1116, 1117, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_89 :
    m7bbco_00aba_odBoxOk 2
      ⟨1117, 1118, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_90 :
    m7bbco_00aba_odBoxOk 2
      ⟨559, 560, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_91 :
    m7bbco_00aba_odBoxOk 2
      ⟨560, 561, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_92 :
    m7bbco_00aba_odBoxOk 2
      ⟨561, 562, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_93 :
    m7bbco_00aba_odBoxOk 2
      ⟨562, 563, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_94 :
    m7bbco_00aba_odBoxOk 2
      ⟨563, 564, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_95 :
    m7bbco_00aba_odBoxOk 2
      ⟨564, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_96 :
    m7bbco_00aba_odBoxOk 2
      ⟨565, 566, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_97 :
    m7bbco_00aba_odBoxOk 2
      ⟨566, 567, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_98 :
    m7bbco_00aba_odBoxOk 2
      ⟨567, 568, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_99 :
    m7bbco_00aba_odBoxOk 2
      ⟨568, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_100 :
    m7bbco_00aba_odBoxOk 2
      ⟨569, 570, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_101 :
    m7bbco_00aba_odBoxOk 2
      ⟨285, 286, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_102 :
    m7bbco_00aba_odBoxOk 2
      ⟨286, 287, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_103 :
    m7bbco_00aba_odBoxOk 2
      ⟨287, 288, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_104 :
    m7bbco_00aba_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_105 :
    m7bbco_00aba_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_106 :
    m7bbco_00aba_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_107 :
    m7bbco_00aba_odBoxOk 2
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_108 :
    m7bbco_00aba_odBoxOk 2
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_109 :
    m7bbco_00aba_odBoxOk 2
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_110 :
    m7bbco_00aba_odBoxOk 2
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_111 :
    m7bbco_00aba_odBoxOk 2
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_112 :
    m7bbco_00aba_odBoxOk 2
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_113 :
    m7bbco_00aba_odBoxOk 2
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_114 :
    m7bbco_00aba_odBoxOk 2
      ⟨298, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_115 :
    m7bbco_00aba_odBoxOk 2
      ⟨299, 301, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_116 :
    m7bbco_00aba_odBoxOk 2
      ⟨301, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_117 :
    m7bbco_00aba_odBoxOk 2
      ⟨303, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_118 :
    m7bbco_00aba_odBoxOk 2
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_119 :
    m7bbco_00aba_odBoxOk 2
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_120 :
    m7bbco_00aba_odBoxOk 2
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_121 :
    m7bbco_00aba_odBoxOk 2
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_122 :
    m7bbco_00aba_odBoxOk 2
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_123 :
    m7bbco_00aba_odBoxOk 2
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_124 :
    m7bbco_00aba_odBoxOk 2
      ⟨317, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_125 :
    m7bbco_00aba_odBoxOk 2
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_126 :
    m7bbco_00aba_odBoxOk 2
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_127 :
    m7bbco_00aba_odBoxOk 2
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_128 :
    m7bbco_00aba_odBoxOk 2
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_129 :
    m7bbco_00aba_odBoxOk 2
      ⟨327, 329, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_130 :
    m7bbco_00aba_odBoxOk 2
      ⟨329, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_131 :
    m7bbco_00aba_odBoxOk 2
      ⟨331, 333, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_132 :
    m7bbco_00aba_odBoxOk 2
      ⟨333, 335, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_133 :
    m7bbco_00aba_odBoxOk 2
      ⟨335, 337, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_134 :
    m7bbco_00aba_odBoxOk 2
      ⟨337, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_135 :
    m7bbco_00aba_odBoxOk 2
      ⟨339, 341, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_136 :
    m7bbco_00aba_odBoxOk 2
      ⟨341, 345, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_137 :
    m7bbco_00aba_odBoxOk 2
      ⟨345, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_138 :
    m7bbco_00aba_odBoxOk 2
      ⟨349, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_139 :
    m7bbco_00aba_odBoxOk 2
      ⟨353, 357, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_140 :
    m7bbco_00aba_odBoxOk 2
      ⟨357, 361, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_141 :
    m7bbco_00aba_odBoxOk 2
      ⟨361, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_142 :
    m7bbco_00aba_odBoxOk 2
      ⟨365, 369, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_143 :
    m7bbco_00aba_odBoxOk 2
      ⟨369, 373, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_144 :
    m7bbco_00aba_odBoxOk 2
      ⟨373, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_145 :
    m7bbco_00aba_odBoxOk 2
      ⟨377, 381, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_146 :
    m7bbco_00aba_odBoxOk 2
      ⟨381, 385, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_147 :
    m7bbco_00aba_odBoxOk 2
      ⟨385, 389, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_148 :
    m7bbco_00aba_odBoxOk 2
      ⟨389, 393, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_149 :
    m7bbco_00aba_odBoxOk 2
      ⟨393, 397, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_150 :
    m7bbco_00aba_odBoxOk 2
      ⟨397, 401, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_151 :
    m7bbco_00aba_odBoxOk 2
      ⟨401, 405, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_152 :
    m7bbco_00aba_odBoxOk 2
      ⟨405, 409, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_153 :
    m7bbco_00aba_odBoxOk 2
      ⟨409, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_154 :
    m7bbco_00aba_odBoxOk 2
      ⟨413, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_155 :
    m7bbco_00aba_odBoxOk 2
      ⟨417, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_156 :
    m7bbco_00aba_odBoxOk 2
      ⟨421, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_157 :
    m7bbco_00aba_odBoxOk 2
      ⟨425, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_158 :
    m7bbco_00aba_odBoxOk 2
      ⟨429, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_159 :
    m7bbco_00aba_odBoxOk 2
      ⟨433, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_160 :
    m7bbco_00aba_odBoxOk 2
      ⟨437, 441, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_161 :
    m7bbco_00aba_odBoxOk 2
      ⟨441, 445, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_162 :
    m7bbco_00aba_odBoxOk 2
      ⟨445, 449, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_163 :
    m7bbco_00aba_odBoxOk 2
      ⟨449, 453, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_164 :
    m7bbco_00aba_odBoxOk 2
      ⟨453, 457, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_165 :
    m7bbco_00aba_odBoxOk 2
      ⟨457, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_166 :
    m7bbco_00aba_odBoxOk 2
      ⟨461, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_167 :
    m7bbco_00aba_odBoxOk 2
      ⟨465, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_168 :
    m7bbco_00aba_odBoxOk 2
      ⟨469, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_169 :
    m7bbco_00aba_odBoxOk 2
      ⟨473, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_170 :
    m7bbco_00aba_odBoxOk 2
      ⟨477, 481, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_171 :
    m7bbco_00aba_odBoxOk 2
      ⟨481, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_172 :
    m7bbco_00aba_odBoxOk 2
      ⟨485, 489, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_173 :
    m7bbco_00aba_odBoxOk 2
      ⟨489, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_174 :
    m7bbco_00aba_odBoxOk 2
      ⟨493, 497, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_175 :
    m7bbco_00aba_odBoxOk 2
      ⟨497, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_176 :
    m7bbco_00aba_odBoxOk 2
      ⟨501, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_177 :
    m7bbco_00aba_odBoxOk 2
      ⟨505, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_178 :
    m7bbco_00aba_odBoxOk 2
      ⟨509, 513, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_179 :
    m7bbco_00aba_odBoxOk 2
      ⟨513, 517, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_180 :
    m7bbco_00aba_odBoxOk 2
      ⟨517, 525, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_181 :
    m7bbco_00aba_odBoxOk 2
      ⟨525, 533, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_182 :
    m7bbco_00aba_odBoxOk 2
      ⟨533, 541, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_183 :
    m7bbco_00aba_odBoxOk 2
      ⟨541, 549, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_184 :
    m7bbco_00aba_odBoxOk 2
      ⟨549, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_185 :
    m7bbco_00aba_odBoxOk 2
      ⟨557, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_186 :
    m7bbco_00aba_odBoxOk 2
      ⟨565, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_187 :
    m7bbco_00aba_odBoxOk 2
      ⟨573, 581, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_188 :
    m7bbco_00aba_odBoxOk 2
      ⟨581, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_189 :
    m7bbco_00aba_odBoxOk 2
      ⟨589, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_190 :
    m7bbco_00aba_odBoxOk 2
      ⟨597, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_191 :
    m7bbco_00aba_odBoxOk 2
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_192 :
    m7bbco_00aba_odBoxOk 2
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_193 :
    m7bbco_00aba_odBoxOk 2
      ⟨621, 629, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_194 :
    m7bbco_00aba_odBoxOk 2
      ⟨629, 637, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_195 :
    m7bbco_00aba_odBoxOk 2
      ⟨637, 653, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_196 :
    m7bbco_00aba_odBoxOk 2
      ⟨653, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_197 :
    m7bbco_00aba_odBoxOk 2
      ⟨669, 685, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_198 :
    m7bbco_00aba_odBoxOk 2
      ⟨685, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_199 :
    m7bbco_00aba_odBoxOk 2
      ⟨701, 717, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_200 :
    m7bbco_00aba_odBoxOk 2
      ⟨717, 733, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_201 :
    m7bbco_00aba_odBoxOk 2
      ⟨733, 749, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_202 :
    m7bbco_00aba_odBoxOk 2
      ⟨749, 765, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_203 :
    m7bbco_00aba_odBoxOk 2
      ⟨765, 781, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_204 :
    m7bbco_00aba_odBoxOk 2
      ⟨781, 797, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_205 :
    m7bbco_00aba_odBoxOk 2
      ⟨797, 813, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_206 :
    m7bbco_00aba_odBoxOk 2
      ⟨813, 829, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_207 :
    m7bbco_00aba_odBoxOk 2
      ⟨829, 861, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_208 :
    m7bbco_00aba_odBoxOk 2
      ⟨861, 893, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_209 :
    m7bbco_00aba_odBoxOk 2
      ⟨893, 925, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_210 :
    m7bbco_00aba_odBoxOk 2
      ⟨925, 957, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_211 :
    m7bbco_00aba_odBoxOk 2
      ⟨957, 989, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_212 :
    m7bbco_00aba_odBoxOk 2
      ⟨989, 1021, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_213 :
    m7bbco_00aba_odBoxOk 2
      ⟨1021, 1053, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_214 :
    m7bbco_00aba_odBoxOk 2
      ⟨1053, 1085, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_215 :
    m7bbco_00aba_odBoxOk 2
      ⟨1085, 1117, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_216 :
    m7bbco_00aba_odBoxOk 2
      ⟨1117, 1149, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_217 :
    m7bbco_00aba_odBoxOk 2
      ⟨1149, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_218 :
    m7bbco_00aba_odBoxOk 2
      ⟨1181, 1245, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_219 :
    m7bbco_00aba_odBoxOk 2
      ⟨1245, 1309, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_220 :
    m7bbco_00aba_odBoxOk 2
      ⟨1309, 1373, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_221 :
    m7bbco_00aba_odBoxOk 2
      ⟨1373, 1437, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_222 :
    m7bbco_00aba_odBoxOk 2
      ⟨1437, 1501, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_223 :
    m7bbco_00aba_odBoxOk 2
      ⟨1501, 1565, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_224 :
    m7bbco_00aba_odBoxOk 2
      ⟨1565, 1629, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_225 :
    m7bbco_00aba_odBoxOk 2
      ⟨1629, 1693, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_226 :
    m7bbco_00aba_odBoxOk 2
      ⟨1693, 1757, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_227 :
    m7bbco_00aba_odBoxOk 2
      ⟨1757, 1821, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_228 :
    m7bbco_00aba_odBoxOk 2
      ⟨1821, 1949, 64, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_229 :
    m7bbco_00aba_odBoxOk 2
      ⟨1949, 2077, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_230 :
    m7bbco_00aba_odBoxOk 2
      ⟨2077, 2205, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_231 :
    m7bbco_00aba_odBoxOk 2
      ⟨2205, 2333, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_232 :
    m7bbco_00aba_odBoxOk 2
      ⟨2333, 2461, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_233 :
    m7bbco_00aba_odBoxOk 2
      ⟨2461, 2589, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_234 :
    m7bbco_00aba_odBoxOk 2
      ⟨2589, 2717, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_235 :
    m7bbco_00aba_odBoxOk 2
      ⟨2717, 2845, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_236 :
    m7bbco_00aba_odBoxOk 2
      ⟨2845, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 2
      48 1
      540 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 2
      48 1
      3 1 (m7bbco_00aba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_59 <|
  hr
private theorem m7bbco_00aba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 2
      48 1
      309 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 2
      48 1
      540 128 (m7bbco_00aba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_119 <|
  hr
private theorem m7bbco_00aba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 2
      48 1
      517 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 2
      48 1
      309 64 (m7bbco_00aba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_179 <|
  hr
private theorem m7bbco_00aba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 2
      48 1
      517 64 m7bbco_00aba_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od2_236 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbco_00aba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 2
      48 1
      3 1 m7bbco_00aba_od2_boxes = true :=
  m7bbco_00aba_od2_ok_s0 <|
  m7bbco_00aba_od2_ok_s1 <|
  m7bbco_00aba_od2_ok_s2 <|
  m7bbco_00aba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
