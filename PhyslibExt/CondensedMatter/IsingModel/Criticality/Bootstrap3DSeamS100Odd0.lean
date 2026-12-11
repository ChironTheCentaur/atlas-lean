/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Core

/-!
# Mixed Odd Chunk 0 for `[0.5145,0.515]x[1.368,1.3695]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `sms1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms1_00_od0_0 :
    sms1_00_odBoxOk 0
      ⟨24, 25, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_1 :
    sms1_00_odBoxOk 0
      ⟨25, 26, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_2 :
    sms1_00_odBoxOk 0
      ⟨26, 27, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_3 :
    sms1_00_odBoxOk 0
      ⟨27, 28, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_4 :
    sms1_00_odBoxOk 0
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_5 :
    sms1_00_odBoxOk 0
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_6 :
    sms1_00_odBoxOk 0
      ⟨30, 31, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_7 :
    sms1_00_odBoxOk 0
      ⟨31, 32, 8, 45, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_8 :
    sms1_00_odBoxOk 0
      ⟨32, 33, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_9 :
    sms1_00_odBoxOk 0
      ⟨33, 34, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_10 :
    sms1_00_odBoxOk 0
      ⟨34, 35, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_11 :
    sms1_00_odBoxOk 0
      ⟨35, 36, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_12 :
    sms1_00_odBoxOk 0
      ⟨36, 37, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_13 :
    sms1_00_odBoxOk 0
      ⟨37, 38, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_14 :
    sms1_00_odBoxOk 0
      ⟨38, 39, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_15 :
    sms1_00_odBoxOk 0
      ⟨39, 40, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_16 :
    sms1_00_odBoxOk 0
      ⟨40, 41, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_17 :
    sms1_00_odBoxOk 0
      ⟨41, 42, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_18 :
    sms1_00_odBoxOk 0
      ⟨42, 43, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_19 :
    sms1_00_odBoxOk 0
      ⟨43, 44, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_20 :
    sms1_00_odBoxOk 0
      ⟨44, 45, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_21 :
    sms1_00_odBoxOk 0
      ⟨45, 46, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_22 :
    sms1_00_odBoxOk 0
      ⟨46, 47, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_23 :
    sms1_00_odBoxOk 0
      ⟨47, 48, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_24 :
    sms1_00_odBoxOk 0
      ⟨48, 49, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_25 :
    sms1_00_odBoxOk 0
      ⟨49, 50, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_26 :
    sms1_00_odBoxOk 0
      ⟨50, 51, 8, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_27 :
    sms1_00_odBoxOk 0
      ⟨102, 103, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_28 :
    sms1_00_odBoxOk 0
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_29 :
    sms1_00_odBoxOk 0
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_30 :
    sms1_00_odBoxOk 0
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_31 :
    sms1_00_odBoxOk 0
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_32 :
    sms1_00_odBoxOk 0
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_33 :
    sms1_00_odBoxOk 0
      ⟨108, 109, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_34 :
    sms1_00_odBoxOk 0
      ⟨109, 110, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_35 :
    sms1_00_odBoxOk 0
      ⟨220, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_36 :
    sms1_00_odBoxOk 0
      ⟨221, 222, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_37 :
    sms1_00_odBoxOk 0
      ⟨222, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_38 :
    sms1_00_odBoxOk 0
      ⟨223, 224, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_39 :
    sms1_00_odBoxOk 0
      ⟨224, 225, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_40 :
    sms1_00_odBoxOk 0
      ⟨225, 226, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_41 :
    sms1_00_odBoxOk 0
      ⟨226, 227, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_42 :
    sms1_00_odBoxOk 0
      ⟨227, 228, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_43 :
    sms1_00_odBoxOk 0
      ⟨228, 229, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_44 :
    sms1_00_odBoxOk 0
      ⟨229, 230, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_45 :
    sms1_00_odBoxOk 0
      ⟨230, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_46 :
    sms1_00_odBoxOk 0
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_47 :
    sms1_00_odBoxOk 0
      ⟨232, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_48 :
    sms1_00_odBoxOk 0
      ⟨233, 234, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_49 :
    sms1_00_odBoxOk 0
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_50 :
    sms1_00_odBoxOk 0
      ⟨235, 237, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_51 :
    sms1_00_odBoxOk 0
      ⟨237, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_52 :
    sms1_00_odBoxOk 0
      ⟨239, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_53 :
    sms1_00_odBoxOk 0
      ⟨241, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_54 :
    sms1_00_odBoxOk 0
      ⟨243, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_55 :
    sms1_00_odBoxOk 0
      ⟨245, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_56 :
    sms1_00_odBoxOk 0
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_57 :
    sms1_00_odBoxOk 0
      ⟨249, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_58 :
    sms1_00_odBoxOk 0
      ⟨251, 253, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_59 :
    sms1_00_odBoxOk 0
      ⟨253, 257, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_60 :
    sms1_00_odBoxOk 0
      ⟨257, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_61 :
    sms1_00_odBoxOk 0
      ⟨261, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_62 :
    sms1_00_odBoxOk 0
      ⟨265, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_63 :
    sms1_00_odBoxOk 0
      ⟨269, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_64 :
    sms1_00_odBoxOk 0
      ⟨273, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_65 :
    sms1_00_odBoxOk 0
      ⟨277, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_66 :
    sms1_00_odBoxOk 0
      ⟨281, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_67 :
    sms1_00_odBoxOk 0
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_68 :
    sms1_00_odBoxOk 0
      ⟨289, 293, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_69 :
    sms1_00_odBoxOk 0
      ⟨293, 297, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_70 :
    sms1_00_odBoxOk 0
      ⟨297, 305, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_71 :
    sms1_00_odBoxOk 0
      ⟨305, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_72 :
    sms1_00_odBoxOk 0
      ⟨313, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_73 :
    sms1_00_odBoxOk 0
      ⟨321, 329, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_74 :
    sms1_00_odBoxOk 0
      ⟨329, 337, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_75 :
    sms1_00_odBoxOk 0
      ⟨337, 345, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_76 :
    sms1_00_odBoxOk 0
      ⟨345, 353, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_77 :
    sms1_00_odBoxOk 0
      ⟨353, 361, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_78 :
    sms1_00_odBoxOk 0
      ⟨361, 369, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_79 :
    sms1_00_odBoxOk 0
      ⟨369, 377, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_80 :
    sms1_00_odBoxOk 0
      ⟨377, 385, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_81 :
    sms1_00_odBoxOk 0
      ⟨385, 393, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_82 :
    sms1_00_odBoxOk 0
      ⟨393, 401, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_83 :
    sms1_00_odBoxOk 0
      ⟨401, 409, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_84 :
    sms1_00_odBoxOk 0
      ⟨409, 417, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_85 :
    sms1_00_odBoxOk 0
      ⟨417, 433, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_86 :
    sms1_00_odBoxOk 0
      ⟨433, 449, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_87 :
    sms1_00_odBoxOk 0
      ⟨449, 465, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_88 :
    sms1_00_odBoxOk 0
      ⟨465, 481, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_89 :
    sms1_00_odBoxOk 0
      ⟨481, 497, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_90 :
    sms1_00_odBoxOk 0
      ⟨497, 513, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_91 :
    sms1_00_odBoxOk 0
      ⟨513, 529, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_92 :
    sms1_00_odBoxOk 0
      ⟨529, 545, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_93 :
    sms1_00_odBoxOk 0
      ⟨545, 561, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_94 :
    sms1_00_odBoxOk 0
      ⟨561, 577, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_95 :
    sms1_00_odBoxOk 0
      ⟨577, 593, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_96 :
    sms1_00_odBoxOk 0
      ⟨593, 609, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_97 :
    sms1_00_odBoxOk 0
      ⟨609, 625, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_98 :
    sms1_00_odBoxOk 0
      ⟨625, 641, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_99 :
    sms1_00_odBoxOk 0
      ⟨641, 657, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_100 :
    sms1_00_odBoxOk 0
      ⟨657, 673, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_101 :
    sms1_00_odBoxOk 0
      ⟨673, 705, 32, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_102 :
    sms1_00_odBoxOk 0
      ⟨705, 737, 32, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_103 :
    sms1_00_odBoxOk 0
      ⟨737, 769, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_104 :
    sms1_00_odBoxOk 0
      ⟨769, 801, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_105 :
    sms1_00_odBoxOk 0
      ⟨801, 833, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_106 :
    sms1_00_odBoxOk 0
      ⟨833, 865, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_107 :
    sms1_00_odBoxOk 0
      ⟨865, 897, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_108 :
    sms1_00_odBoxOk 0
      ⟨897, 929, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_109 :
    sms1_00_odBoxOk 0
      ⟨929, 961, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_110 :
    sms1_00_odBoxOk 0
      ⟨961, 993, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_111 :
    sms1_00_odBoxOk 0
      ⟨993, 1025, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_112 :
    sms1_00_odBoxOk 0
      ⟨1025, 1057, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_113 :
    sms1_00_odBoxOk 0
      ⟨1057, 1089, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_114 :
    sms1_00_odBoxOk 0
      ⟨1089, 1121, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_115 :
    sms1_00_odBoxOk 0
      ⟨1121, 1153, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_116 :
    sms1_00_odBoxOk 0
      ⟨1153, 1217, 32, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_117 :
    sms1_00_odBoxOk 0
      ⟨1217, 1281, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_118 :
    sms1_00_odBoxOk 0
      ⟨1281, 1345, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_119 :
    sms1_00_odBoxOk 0
      ⟨1345, 1409, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_120 :
    sms1_00_odBoxOk 0
      ⟨2818, 2945, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_121 :
    sms1_00_odBoxOk 0
      ⟨2945, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 0
      48 1
      257 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 0
      48 1
      3 1 (sms1_00_od0_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_59 <|
  hr
private theorem sms1_00_od0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 0
      48 1
      1409 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 0
      48 1
      257 32 (sms1_00_od0_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_119 <|
  hr
private theorem sms1_00_od0_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 0
      48 1
      1409 32 sms1_00_od0_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od0_121 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms1_00_od0_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 0
      48 1
      3 1 sms1_00_od0_boxes = true :=
  sms1_00_od0_ok_s0 <|
  sms1_00_od0_ok_s1 <|
  sms1_00_od0_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
