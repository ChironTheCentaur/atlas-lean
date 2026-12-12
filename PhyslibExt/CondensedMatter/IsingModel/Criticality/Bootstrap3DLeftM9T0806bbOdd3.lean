/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0806bbCore

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.517]x[1.399,1.3995]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t08_06bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_06bb_od3_0 :
    m9t08_06bb_odBoxOk 3
      ⟨256, 257, 64, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_1 :
    m9t08_06bb_odBoxOk 3
      ⟨257, 259, 64, 56, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_2 :
    m9t08_06bb_odBoxOk 3
      ⟨259, 261, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_3 :
    m9t08_06bb_odBoxOk 3
      ⟨261, 263, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_4 :
    m9t08_06bb_odBoxOk 3
      ⟨263, 265, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_5 :
    m9t08_06bb_odBoxOk 3
      ⟨265, 267, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_6 :
    m9t08_06bb_odBoxOk 3
      ⟨267, 269, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_7 :
    m9t08_06bb_odBoxOk 3
      ⟨269, 271, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_8 :
    m9t08_06bb_odBoxOk 3
      ⟨271, 273, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_9 :
    m9t08_06bb_odBoxOk 3
      ⟨273, 275, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_10 :
    m9t08_06bb_odBoxOk 3
      ⟨275, 277, 64, 56, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_11 :
    m9t08_06bb_odBoxOk 3
      ⟨277, 279, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_12 :
    m9t08_06bb_odBoxOk 3
      ⟨279, 281, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_13 :
    m9t08_06bb_odBoxOk 3
      ⟨281, 283, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_14 :
    m9t08_06bb_odBoxOk 3
      ⟨283, 285, 64, 56, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_15 :
    m9t08_06bb_odBoxOk 3
      ⟨285, 287, 64, 56, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_16 :
    m9t08_06bb_odBoxOk 3
      ⟨287, 288, 64, 56, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_17 :
    m9t08_06bb_odBoxOk 3
      ⟨576, 577, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_18 :
    m9t08_06bb_odBoxOk 3
      ⟨577, 578, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_19 :
    m9t08_06bb_odBoxOk 3
      ⟨578, 579, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_20 :
    m9t08_06bb_odBoxOk 3
      ⟨579, 580, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_21 :
    m9t08_06bb_odBoxOk 3
      ⟨580, 581, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_22 :
    m9t08_06bb_odBoxOk 3
      ⟨581, 582, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_23 :
    m9t08_06bb_odBoxOk 3
      ⟨582, 583, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_24 :
    m9t08_06bb_odBoxOk 3
      ⟨583, 584, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_25 :
    m9t08_06bb_odBoxOk 3
      ⟨584, 585, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_26 :
    m9t08_06bb_odBoxOk 3
      ⟨585, 586, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_27 :
    m9t08_06bb_odBoxOk 3
      ⟨586, 587, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_28 :
    m9t08_06bb_odBoxOk 3
      ⟨587, 588, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_29 :
    m9t08_06bb_odBoxOk 3
      ⟨588, 589, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_30 :
    m9t08_06bb_odBoxOk 3
      ⟨589, 590, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_31 :
    m9t08_06bb_odBoxOk 3
      ⟨1180, 1181, 256, 62, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_32 :
    m9t08_06bb_odBoxOk 3
      ⟨1181, 1182, 256, 62, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_33 :
    m9t08_06bb_odBoxOk 3
      ⟨1182, 1183, 256, 62, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_34 :
    m9t08_06bb_odBoxOk 3
      ⟨1183, 1184, 256, 62, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_35 :
    m9t08_06bb_odBoxOk 3
      ⟨1184, 1185, 256, 62, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_36 :
    m9t08_06bb_odBoxOk 3
      ⟨1185, 1186, 256, 62, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_37 :
    m9t08_06bb_odBoxOk 3
      ⟨1186, 1187, 256, 62, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_38 :
    m9t08_06bb_odBoxOk 3
      ⟨1187, 1188, 256, 62, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_39 :
    m9t08_06bb_odBoxOk 3
      ⟨1188, 1189, 256, 62, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_40 :
    m9t08_06bb_odBoxOk 3
      ⟨1189, 1190, 256, 62, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_41 :
    m9t08_06bb_odBoxOk 3
      ⟨1190, 1191, 256, 62, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_42 :
    m9t08_06bb_odBoxOk 3
      ⟨1191, 1192, 256, 62, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_43 :
    m9t08_06bb_odBoxOk 3
      ⟨596, 597, 128, 56, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_44 :
    m9t08_06bb_odBoxOk 3
      ⟨597, 598, 128, 56, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_45 :
    m9t08_06bb_odBoxOk 3
      ⟨598, 599, 128, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_46 :
    m9t08_06bb_odBoxOk 3
      ⟨599, 600, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_47 :
    m9t08_06bb_odBoxOk 3
      ⟨600, 601, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_48 :
    m9t08_06bb_odBoxOk 3
      ⟨601, 602, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_49 :
    m9t08_06bb_odBoxOk 3
      ⟨602, 603, 128, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_50 :
    m9t08_06bb_odBoxOk 3
      ⟨603, 604, 128, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_51 :
    m9t08_06bb_odBoxOk 3
      ⟨302, 303, 64, 56, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_52 :
    m9t08_06bb_odBoxOk 3
      ⟨303, 304, 64, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_53 :
    m9t08_06bb_odBoxOk 3
      ⟨304, 305, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_54 :
    m9t08_06bb_odBoxOk 3
      ⟨305, 306, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_55 :
    m9t08_06bb_odBoxOk 3
      ⟨306, 307, 64, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_56 :
    m9t08_06bb_odBoxOk 3
      ⟨307, 308, 64, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_57 :
    m9t08_06bb_odBoxOk 3
      ⟨308, 309, 64, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_58 :
    m9t08_06bb_odBoxOk 3
      ⟨309, 310, 64, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_59 :
    m9t08_06bb_odBoxOk 3
      ⟨155, 156, 32, 56, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_60 :
    m9t08_06bb_odBoxOk 3
      ⟨156, 157, 32, 56, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_61 :
    m9t08_06bb_odBoxOk 3
      ⟨157, 158, 32, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_62 :
    m9t08_06bb_odBoxOk 3
      ⟨158, 159, 32, 56, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_63 :
    m9t08_06bb_odBoxOk 3
      ⟨159, 160, 32, 56, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_64 :
    m9t08_06bb_odBoxOk 3
      ⟨160, 161, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_65 :
    m9t08_06bb_odBoxOk 3
      ⟨161, 162, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_66 :
    m9t08_06bb_odBoxOk 3
      ⟨162, 163, 32, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_67 :
    m9t08_06bb_odBoxOk 3
      ⟨163, 164, 32, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_68 :
    m9t08_06bb_odBoxOk 3
      ⟨82, 83, 16, 55, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_69 :
    m9t08_06bb_odBoxOk 3
      ⟨83, 84, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_70 :
    m9t08_06bb_odBoxOk 3
      ⟨84, 85, 16, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_71 :
    m9t08_06bb_odBoxOk 3
      ⟨85, 86, 16, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_72 :
    m9t08_06bb_odBoxOk 3
      ⟨86, 87, 16, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_73 :
    m9t08_06bb_odBoxOk 3
      ⟨87, 88, 16, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_74 :
    m9t08_06bb_odBoxOk 3
      ⟨88, 89, 16, 55, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_75 :
    m9t08_06bb_odBoxOk 3
      ⟨89, 90, 16, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_76 :
    m9t08_06bb_odBoxOk 3
      ⟨90, 91, 16, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_77 :
    m9t08_06bb_odBoxOk 3
      ⟨91, 92, 16, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_78 :
    m9t08_06bb_odBoxOk 3
      ⟨92, 93, 16, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_79 :
    m9t08_06bb_odBoxOk 3
      ⟨93, 94, 16, 55, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_80 :
    m9t08_06bb_odBoxOk 3
      ⟨47, 48, 8, 55, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_81 :
    m9t08_06bb_odBoxOk 3
      ⟨48, 49, 8, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_82 :
    m9t08_06bb_odBoxOk 3
      ⟨49, 50, 8, 54, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_83 :
    m9t08_06bb_odBoxOk 3
      ⟨50, 51, 8, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_84 :
    m9t08_06bb_odBoxOk 3
      ⟨51, 52, 8, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_85 :
    m9t08_06bb_odBoxOk 3
      ⟨52, 53, 8, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_86 :
    m9t08_06bb_odBoxOk 3
      ⟨53, 54, 8, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_87 :
    m9t08_06bb_odBoxOk 3
      ⟨54, 55, 8, 54, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_88 :
    m9t08_06bb_odBoxOk 3
      ⟨55, 56, 8, 54, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_89 :
    m9t08_06bb_odBoxOk 3
      ⟨56, 57, 8, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_90 :
    m9t08_06bb_odBoxOk 3
      ⟨57, 58, 8, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_91 :
    m9t08_06bb_odBoxOk 3
      ⟨58, 59, 8, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_92 :
    m9t08_06bb_odBoxOk 3
      ⟨59, 60, 8, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_93 :
    m9t08_06bb_odBoxOk 3
      ⟨60, 61, 8, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_94 :
    m9t08_06bb_odBoxOk 3
      ⟨61, 62, 8, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_95 :
    m9t08_06bb_odBoxOk 3
      ⟨62, 63, 8, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_96 :
    m9t08_06bb_odBoxOk 3
      ⟨63, 64, 8, 53, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_97 :
    m9t08_06bb_odBoxOk 3
      ⟨64, 65, 8, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_98 :
    m9t08_06bb_odBoxOk 3
      ⟨65, 66, 8, 52, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_99 :
    m9t08_06bb_odBoxOk 3
      ⟨66, 67, 8, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_100 :
    m9t08_06bb_odBoxOk 3
      ⟨67, 68, 8, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_101 :
    m9t08_06bb_odBoxOk 3
      ⟨68, 69, 8, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_102 :
    m9t08_06bb_odBoxOk 3
      ⟨69, 70, 8, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_103 :
    m9t08_06bb_odBoxOk 3
      ⟨70, 71, 8, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_104 :
    m9t08_06bb_odBoxOk 3
      ⟨71, 72, 8, 52, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_105 :
    m9t08_06bb_odBoxOk 3
      ⟨72, 73, 8, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_106 :
    m9t08_06bb_odBoxOk 3
      ⟨73, 74, 8, 51, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_107 :
    m9t08_06bb_odBoxOk 3
      ⟨74, 75, 8, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_108 :
    m9t08_06bb_odBoxOk 3
      ⟨75, 76, 8, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_109 :
    m9t08_06bb_odBoxOk 3
      ⟨76, 77, 8, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_110 :
    m9t08_06bb_odBoxOk 3
      ⟨77, 78, 8, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_111 :
    m9t08_06bb_odBoxOk 3
      ⟨78, 79, 8, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_112 :
    m9t08_06bb_odBoxOk 3
      ⟨79, 80, 8, 51, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_113 :
    m9t08_06bb_odBoxOk 3
      ⟨80, 81, 8, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_114 :
    m9t08_06bb_odBoxOk 3
      ⟨81, 82, 8, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_115 :
    m9t08_06bb_odBoxOk 3
      ⟨82, 83, 8, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_116 :
    m9t08_06bb_odBoxOk 3
      ⟨83, 84, 8, 50, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_117 :
    m9t08_06bb_odBoxOk 3
      ⟨84, 85, 8, 50, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_118 :
    m9t08_06bb_odBoxOk 3
      ⟨170, 171, 16, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_119 :
    m9t08_06bb_odBoxOk 3
      ⟨171, 172, 16, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_120 :
    m9t08_06bb_odBoxOk 3
      ⟨172, 173, 16, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_121 :
    m9t08_06bb_odBoxOk 3
      ⟨173, 174, 16, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_122 :
    m9t08_06bb_odBoxOk 3
      ⟨174, 175, 16, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_123 :
    m9t08_06bb_odBoxOk 3
      ⟨175, 176, 16, 50, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_124 :
    m9t08_06bb_odBoxOk 3
      ⟨176, 177, 16, 49, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_125 :
    m9t08_06bb_odBoxOk 3
      ⟨177, 178, 16, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_126 :
    m9t08_06bb_odBoxOk 3
      ⟨178, 179, 16, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_127 :
    m9t08_06bb_odBoxOk 3
      ⟨179, 180, 16, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_128 :
    m9t08_06bb_odBoxOk 3
      ⟨180, 181, 16, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_129 :
    m9t08_06bb_odBoxOk 3
      ⟨181, 182, 16, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_130 :
    m9t08_06bb_odBoxOk 3
      ⟨182, 183, 16, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_131 :
    m9t08_06bb_odBoxOk 3
      ⟨366, 367, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_132 :
    m9t08_06bb_odBoxOk 3
      ⟨367, 368, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_133 :
    m9t08_06bb_odBoxOk 3
      ⟨368, 369, 32, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_134 :
    m9t08_06bb_odBoxOk 3
      ⟨369, 370, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_135 :
    m9t08_06bb_odBoxOk 3
      ⟨370, 371, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_136 :
    m9t08_06bb_odBoxOk 3
      ⟨371, 372, 32, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_137 :
    m9t08_06bb_odBoxOk 3
      ⟨372, 373, 32, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_138 :
    m9t08_06bb_odBoxOk 3
      ⟨373, 374, 32, 49, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_139 :
    m9t08_06bb_odBoxOk 3
      ⟨748, 749, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_140 :
    m9t08_06bb_odBoxOk 3
      ⟨749, 750, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_141 :
    m9t08_06bb_odBoxOk 3
      ⟨750, 751, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_142 :
    m9t08_06bb_odBoxOk 3
      ⟨751, 752, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_143 :
    m9t08_06bb_odBoxOk 3
      ⟨752, 753, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_144 :
    m9t08_06bb_odBoxOk 3
      ⟨753, 754, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_145 :
    m9t08_06bb_odBoxOk 3
      ⟨754, 755, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_146 :
    m9t08_06bb_odBoxOk 3
      ⟨755, 756, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_147 :
    m9t08_06bb_odBoxOk 3
      ⟨756, 757, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_148 :
    m9t08_06bb_odBoxOk 3
      ⟨757, 758, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_149 :
    m9t08_06bb_odBoxOk 3
      ⟨758, 759, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_150 :
    m9t08_06bb_odBoxOk 3
      ⟨759, 761, 64, 49, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_151 :
    m9t08_06bb_odBoxOk 3
      ⟨761, 763, 64, 49, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_152 :
    m9t08_06bb_odBoxOk 3
      ⟨763, 765, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_153 :
    m9t08_06bb_odBoxOk 3
      ⟨765, 767, 64, 49, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_154 :
    m9t08_06bb_odBoxOk 3
      ⟨767, 769, 64, 49, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_155 :
    m9t08_06bb_odBoxOk 3
      ⟨769, 771, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_156 :
    m9t08_06bb_odBoxOk 3
      ⟨771, 773, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_157 :
    m9t08_06bb_odBoxOk 3
      ⟨773, 775, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_158 :
    m9t08_06bb_odBoxOk 3
      ⟨775, 779, 64, 48, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_159 :
    m9t08_06bb_odBoxOk 3
      ⟨779, 783, 64, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_160 :
    m9t08_06bb_odBoxOk 3
      ⟨783, 787, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_161 :
    m9t08_06bb_odBoxOk 3
      ⟨787, 791, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_162 :
    m9t08_06bb_odBoxOk 3
      ⟨791, 795, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_163 :
    m9t08_06bb_odBoxOk 3
      ⟨795, 799, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_164 :
    m9t08_06bb_odBoxOk 3
      ⟨799, 803, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_165 :
    m9t08_06bb_odBoxOk 3
      ⟨803, 807, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_166 :
    m9t08_06bb_odBoxOk 3
      ⟨807, 811, 64, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_167 :
    m9t08_06bb_odBoxOk 3
      ⟨811, 819, 64, 48, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_168 :
    m9t08_06bb_odBoxOk 3
      ⟨819, 827, 64, 48, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_169 :
    m9t08_06bb_odBoxOk 3
      ⟨827, 835, 64, 48, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_170 :
    m9t08_06bb_odBoxOk 3
      ⟨835, 843, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_171 :
    m9t08_06bb_odBoxOk 3
      ⟨843, 851, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_172 :
    m9t08_06bb_odBoxOk 3
      ⟨851, 859, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_173 :
    m9t08_06bb_odBoxOk 3
      ⟨859, 867, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_174 :
    m9t08_06bb_odBoxOk 3
      ⟨867, 875, 64, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_175 :
    m9t08_06bb_odBoxOk 3
      ⟨875, 883, 64, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_176 :
    m9t08_06bb_odBoxOk 3
      ⟨883, 891, 64, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_177 :
    m9t08_06bb_odBoxOk 3
      ⟨891, 899, 64, 47, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_178 :
    m9t08_06bb_odBoxOk 3
      ⟨899, 915, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_179 :
    m9t08_06bb_odBoxOk 3
      ⟨915, 931, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_180 :
    m9t08_06bb_odBoxOk 3
      ⟨931, 947, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_181 :
    m9t08_06bb_odBoxOk 3
      ⟨947, 963, 64, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_182 :
    m9t08_06bb_odBoxOk 3
      ⟨963, 979, 64, 45, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_183 :
    m9t08_06bb_odBoxOk 3
      ⟨979, 995, 64, 45, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_184 :
    m9t08_06bb_odBoxOk 3
      ⟨995, 1011, 64, 45, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_185 :
    m9t08_06bb_odBoxOk 3
      ⟨1011, 1027, 64, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_186 :
    m9t08_06bb_odBoxOk 3
      ⟨1027, 1043, 64, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_187 :
    m9t08_06bb_odBoxOk 3
      ⟨1043, 1059, 64, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_188 :
    m9t08_06bb_odBoxOk 3
      ⟨1059, 1075, 64, 44, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_189 :
    m9t08_06bb_odBoxOk 3
      ⟨1075, 1091, 64, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_190 :
    m9t08_06bb_odBoxOk 3
      ⟨1091, 1107, 64, 43, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_191 :
    m9t08_06bb_odBoxOk 3
      ⟨1107, 1139, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_192 :
    m9t08_06bb_odBoxOk 3
      ⟨1139, 1171, 64, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_193 :
    m9t08_06bb_odBoxOk 3
      ⟨1171, 1203, 64, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_194 :
    m9t08_06bb_odBoxOk 3
      ⟨1203, 1235, 64, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_195 :
    m9t08_06bb_odBoxOk 3
      ⟨1235, 1267, 64, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_196 :
    m9t08_06bb_odBoxOk 3
      ⟨1267, 1299, 64, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_197 :
    m9t08_06bb_odBoxOk 3
      ⟨1299, 1331, 64, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_198 :
    m9t08_06bb_odBoxOk 3
      ⟨1331, 1363, 64, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_199 :
    m9t08_06bb_odBoxOk 3
      ⟨1363, 1395, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_200 :
    m9t08_06bb_odBoxOk 3
      ⟨1395, 1427, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_201 :
    m9t08_06bb_odBoxOk 3
      ⟨1427, 1459, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_202 :
    m9t08_06bb_odBoxOk 3
      ⟨1459, 1491, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_203 :
    m9t08_06bb_odBoxOk 3
      ⟨1491, 1523, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_204 :
    m9t08_06bb_odBoxOk 3
      ⟨1523, 1587, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_205 :
    m9t08_06bb_odBoxOk 3
      ⟨1587, 1651, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_206 :
    m9t08_06bb_odBoxOk 3
      ⟨1651, 1715, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_207 :
    m9t08_06bb_odBoxOk 3
      ⟨1715, 1779, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_208 :
    m9t08_06bb_odBoxOk 3
      ⟨1779, 1843, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_209 :
    m9t08_06bb_odBoxOk 3
      ⟨1843, 1907, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_210 :
    m9t08_06bb_odBoxOk 3
      ⟨1907, 1971, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_211 :
    m9t08_06bb_odBoxOk 3
      ⟨1971, 2035, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_212 :
    m9t08_06bb_odBoxOk 3
      ⟨2035, 2099, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_213 :
    m9t08_06bb_odBoxOk 3
      ⟨2099, 2163, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_214 :
    m9t08_06bb_odBoxOk 3
      ⟨2163, 2227, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_215 :
    m9t08_06bb_odBoxOk 3
      ⟨2227, 2291, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_216 :
    m9t08_06bb_odBoxOk 3
      ⟨2291, 2355, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_217 :
    m9t08_06bb_odBoxOk 3
      ⟨2355, 2483, 64, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_218 :
    m9t08_06bb_odBoxOk 3
      ⟨2483, 2611, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_219 :
    m9t08_06bb_odBoxOk 3
      ⟨2611, 2739, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_220 :
    m9t08_06bb_odBoxOk 3
      ⟨2739, 2867, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_221 :
    m9t08_06bb_odBoxOk 3
      ⟨2867, 2995, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_222 :
    m9t08_06bb_odBoxOk 3
      ⟨2995, 3123, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_223 :
    m9t08_06bb_odBoxOk 3
      ⟨3123, 3251, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_224 :
    m9t08_06bb_odBoxOk 3
      ⟨3251, 3379, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_225 :
    m9t08_06bb_odBoxOk 3
      ⟨3379, 3507, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_226 :
    m9t08_06bb_odBoxOk 3
      ⟨3507, 3635, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_227 :
    m9t08_06bb_odBoxOk 3
      ⟨3635, 3840, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_06bb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_pPos m9t08_06bb_pNeg m9t08_06bb_pPosCol m9t08_06bb_pNegCol
      2067 2068 5596 5598 4000 3
      60 1
      156 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_pPos m9t08_06bb_pNeg m9t08_06bb_pPosCol m9t08_06bb_pNegCol
      2067 2068 5596 5598 4000 3
      60 1
      4 1 (m9t08_06bb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_59 <|
  hr
private theorem m9t08_06bb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_pPos m9t08_06bb_pNeg m9t08_06bb_pPosCol m9t08_06bb_pNegCol
      2067 2068 5596 5598 4000 3
      60 1
      172 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_pPos m9t08_06bb_pNeg m9t08_06bb_pPosCol m9t08_06bb_pNegCol
      2067 2068 5596 5598 4000 3
      60 1
      156 32 (m9t08_06bb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_119 <|
  hr
private theorem m9t08_06bb_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_pPos m9t08_06bb_pNeg m9t08_06bb_pPosCol m9t08_06bb_pNegCol
      2067 2068 5596 5598 4000 3
      60 1
      931 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_pPos m9t08_06bb_pNeg m9t08_06bb_pPosCol m9t08_06bb_pNegCol
      2067 2068 5596 5598 4000 3
      60 1
      172 16 (m9t08_06bb_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_179 <|
  hr
private theorem m9t08_06bb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_pPos m9t08_06bb_pNeg m9t08_06bb_pPosCol m9t08_06bb_pNegCol
      2067 2068 5596 5598 4000 3
      60 1
      931 64 m9t08_06bb_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_06bb_od3_227 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_06bb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_06bb_pPos m9t08_06bb_pNeg m9t08_06bb_pPosCol m9t08_06bb_pNegCol
      2067 2068 5596 5598 4000 3
      60 1
      4 1 m9t08_06bb_od3_boxes = true :=
  m9t08_06bb_od3_ok_s0 <|
  m9t08_06bb_od3_ok_s1 <|
  m9t08_06bb_od3_ok_s2 <|
  m9t08_06bb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
