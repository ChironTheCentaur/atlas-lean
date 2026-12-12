/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B33bCore

/-!
# Mixed Odd Chunk 2 for `[0.5105,0.512]x[1.3175,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m5b_33b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_33b_od2_0 :
    m5b_33b_odBoxOk 2
      ⟨24, 25, 8, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_1 :
    m5b_33b_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_2 :
    m5b_33b_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_3 :
    m5b_33b_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_4 :
    m5b_33b_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_5 :
    m5b_33b_odBoxOk 2
      ⟨108, 109, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_6 :
    m5b_33b_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_7 :
    m5b_33b_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_8 :
    m5b_33b_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_9 :
    m5b_33b_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_10 :
    m5b_33b_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_11 :
    m5b_33b_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_12 :
    m5b_33b_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_13 :
    m5b_33b_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_14 :
    m5b_33b_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_15 :
    m5b_33b_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_16 :
    m5b_33b_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_17 :
    m5b_33b_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_18 :
    m5b_33b_odBoxOk 2
      ⟨233, 235, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_19 :
    m5b_33b_odBoxOk 2
      ⟨235, 237, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_20 :
    m5b_33b_odBoxOk 2
      ⟨237, 239, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_21 :
    m5b_33b_odBoxOk 2
      ⟨239, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_22 :
    m5b_33b_odBoxOk 2
      ⟨241, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_23 :
    m5b_33b_odBoxOk 2
      ⟨243, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_24 :
    m5b_33b_odBoxOk 2
      ⟨245, 247, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_25 :
    m5b_33b_odBoxOk 2
      ⟨247, 249, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_26 :
    m5b_33b_odBoxOk 2
      ⟨249, 251, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_27 :
    m5b_33b_odBoxOk 2
      ⟨251, 253, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_28 :
    m5b_33b_odBoxOk 2
      ⟨253, 255, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_29 :
    m5b_33b_odBoxOk 2
      ⟨255, 257, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_30 :
    m5b_33b_odBoxOk 2
      ⟨257, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_31 :
    m5b_33b_odBoxOk 2
      ⟨259, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_32 :
    m5b_33b_odBoxOk 2
      ⟨261, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_33 :
    m5b_33b_odBoxOk 2
      ⟨263, 265, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_34 :
    m5b_33b_odBoxOk 2
      ⟨265, 266, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_35 :
    m5b_33b_odBoxOk 2
      ⟨266, 267, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_36 :
    m5b_33b_odBoxOk 2
      ⟨267, 268, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_37 :
    m5b_33b_odBoxOk 2
      ⟨268, 269, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_38 :
    m5b_33b_odBoxOk 2
      ⟨269, 270, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_39 :
    m5b_33b_odBoxOk 2
      ⟨270, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_40 :
    m5b_33b_odBoxOk 2
      ⟨271, 272, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_41 :
    m5b_33b_odBoxOk 2
      ⟨272, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_42 :
    m5b_33b_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_43 :
    m5b_33b_odBoxOk 2
      ⟨274, 275, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_44 :
    m5b_33b_odBoxOk 2
      ⟨275, 276, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_45 :
    m5b_33b_odBoxOk 2
      ⟨276, 277, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_46 :
    m5b_33b_odBoxOk 2
      ⟨277, 278, 64, 44, 18, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_47 :
    m5b_33b_odBoxOk 2
      ⟨556, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_48 :
    m5b_33b_odBoxOk 2
      ⟨557, 558, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_49 :
    m5b_33b_odBoxOk 2
      ⟨558, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_50 :
    m5b_33b_odBoxOk 2
      ⟨559, 560, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_51 :
    m5b_33b_odBoxOk 2
      ⟨560, 561, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_52 :
    m5b_33b_odBoxOk 2
      ⟨561, 562, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_53 :
    m5b_33b_odBoxOk 2
      ⟨562, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_54 :
    m5b_33b_odBoxOk 2
      ⟨563, 564, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_55 :
    m5b_33b_odBoxOk 2
      ⟨564, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_56 :
    m5b_33b_odBoxOk 2
      ⟨565, 567, 128, 44, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_57 :
    m5b_33b_odBoxOk 2
      ⟨567, 569, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_58 :
    m5b_33b_odBoxOk 2
      ⟨569, 571, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_59 :
    m5b_33b_odBoxOk 2
      ⟨571, 573, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_60 :
    m5b_33b_odBoxOk 2
      ⟨573, 575, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_61 :
    m5b_33b_odBoxOk 2
      ⟨575, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_62 :
    m5b_33b_odBoxOk 2
      ⟨577, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_63 :
    m5b_33b_odBoxOk 2
      ⟨579, 581, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_64 :
    m5b_33b_odBoxOk 2
      ⟨581, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_65 :
    m5b_33b_odBoxOk 2
      ⟨585, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_66 :
    m5b_33b_odBoxOk 2
      ⟨589, 593, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_67 :
    m5b_33b_odBoxOk 2
      ⟨593, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_68 :
    m5b_33b_odBoxOk 2
      ⟨597, 601, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_69 :
    m5b_33b_odBoxOk 2
      ⟨601, 605, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_70 :
    m5b_33b_odBoxOk 2
      ⟨605, 609, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_71 :
    m5b_33b_odBoxOk 2
      ⟨609, 613, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_72 :
    m5b_33b_odBoxOk 2
      ⟨613, 617, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_73 :
    m5b_33b_odBoxOk 2
      ⟨617, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_74 :
    m5b_33b_odBoxOk 2
      ⟨625, 633, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_75 :
    m5b_33b_odBoxOk 2
      ⟨633, 641, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_76 :
    m5b_33b_odBoxOk 2
      ⟨641, 649, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_77 :
    m5b_33b_odBoxOk 2
      ⟨649, 657, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_78 :
    m5b_33b_odBoxOk 2
      ⟨657, 665, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_79 :
    m5b_33b_odBoxOk 2
      ⟨665, 673, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_80 :
    m5b_33b_odBoxOk 2
      ⟨673, 681, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_81 :
    m5b_33b_odBoxOk 2
      ⟨681, 689, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_82 :
    m5b_33b_odBoxOk 2
      ⟨689, 697, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_83 :
    m5b_33b_odBoxOk 2
      ⟨697, 705, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_84 :
    m5b_33b_odBoxOk 2
      ⟨705, 721, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_85 :
    m5b_33b_odBoxOk 2
      ⟨721, 737, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_86 :
    m5b_33b_odBoxOk 2
      ⟨737, 753, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_87 :
    m5b_33b_odBoxOk 2
      ⟨753, 769, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_88 :
    m5b_33b_odBoxOk 2
      ⟨769, 785, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_89 :
    m5b_33b_odBoxOk 2
      ⟨785, 801, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_90 :
    m5b_33b_odBoxOk 2
      ⟨801, 817, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_91 :
    m5b_33b_odBoxOk 2
      ⟨817, 833, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_92 :
    m5b_33b_odBoxOk 2
      ⟨833, 849, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_93 :
    m5b_33b_odBoxOk 2
      ⟨849, 865, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_94 :
    m5b_33b_odBoxOk 2
      ⟨865, 881, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_95 :
    m5b_33b_odBoxOk 2
      ⟨881, 897, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_96 :
    m5b_33b_odBoxOk 2
      ⟨897, 913, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_97 :
    m5b_33b_odBoxOk 2
      ⟨913, 929, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_98 :
    m5b_33b_odBoxOk 2
      ⟨929, 945, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_99 :
    m5b_33b_odBoxOk 2
      ⟨945, 961, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_100 :
    m5b_33b_odBoxOk 2
      ⟨961, 977, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_101 :
    m5b_33b_odBoxOk 2
      ⟨977, 993, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_102 :
    m5b_33b_odBoxOk 2
      ⟨993, 1009, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_103 :
    m5b_33b_odBoxOk 2
      ⟨1009, 1025, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_104 :
    m5b_33b_odBoxOk 2
      ⟨1025, 1041, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_105 :
    m5b_33b_odBoxOk 2
      ⟨1041, 1057, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_106 :
    m5b_33b_odBoxOk 2
      ⟨1057, 1073, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_107 :
    m5b_33b_odBoxOk 2
      ⟨1073, 1089, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_108 :
    m5b_33b_odBoxOk 2
      ⟨1089, 1105, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_109 :
    m5b_33b_odBoxOk 2
      ⟨1105, 1121, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_110 :
    m5b_33b_odBoxOk 2
      ⟨1121, 1153, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_111 :
    m5b_33b_odBoxOk 2
      ⟨1153, 1185, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_112 :
    m5b_33b_odBoxOk 2
      ⟨1185, 1217, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_113 :
    m5b_33b_odBoxOk 2
      ⟨1217, 1249, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_114 :
    m5b_33b_odBoxOk 2
      ⟨1249, 1281, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_115 :
    m5b_33b_odBoxOk 2
      ⟨1281, 1313, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_116 :
    m5b_33b_odBoxOk 2
      ⟨1313, 1345, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_117 :
    m5b_33b_odBoxOk 2
      ⟨1345, 1377, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_118 :
    m5b_33b_odBoxOk 2
      ⟨1377, 1409, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_119 :
    m5b_33b_odBoxOk 2
      ⟨1409, 1441, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_120 :
    m5b_33b_odBoxOk 2
      ⟨1441, 1473, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_121 :
    m5b_33b_odBoxOk 2
      ⟨1473, 1505, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_122 :
    m5b_33b_odBoxOk 2
      ⟨1505, 1537, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_123 :
    m5b_33b_odBoxOk 2
      ⟨1537, 1569, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_124 :
    m5b_33b_odBoxOk 2
      ⟨1569, 1601, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_125 :
    m5b_33b_odBoxOk 2
      ⟨1601, 1633, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_126 :
    m5b_33b_odBoxOk 2
      ⟨1633, 1665, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_127 :
    m5b_33b_odBoxOk 2
      ⟨1665, 1729, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_128 :
    m5b_33b_odBoxOk 2
      ⟨1729, 1793, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_129 :
    m5b_33b_odBoxOk 2
      ⟨1793, 1857, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_130 :
    m5b_33b_odBoxOk 2
      ⟨1857, 1921, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_131 :
    m5b_33b_odBoxOk 2
      ⟨1921, 1985, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_132 :
    m5b_33b_odBoxOk 2
      ⟨1985, 2049, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_133 :
    m5b_33b_odBoxOk 2
      ⟨2049, 2113, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_134 :
    m5b_33b_odBoxOk 2
      ⟨2113, 2177, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_135 :
    m5b_33b_odBoxOk 2
      ⟨2177, 2241, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_136 :
    m5b_33b_odBoxOk 2
      ⟨2241, 2305, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_137 :
    m5b_33b_odBoxOk 2
      ⟨2305, 2433, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_138 :
    m5b_33b_odBoxOk 2
      ⟨2433, 2561, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_139 :
    m5b_33b_odBoxOk 2
      ⟨2561, 2689, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_140 :
    m5b_33b_odBoxOk 2
      ⟨2689, 2817, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_141 :
    m5b_33b_odBoxOk 2
      ⟨2817, 2945, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_142 :
    m5b_33b_odBoxOk 2
      ⟨2945, 3073, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_143 :
    m5b_33b_odBoxOk 2
      ⟨3073, 3201, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_144 :
    m5b_33b_odBoxOk 2
      ⟨3201, 3329, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_145 :
    m5b_33b_odBoxOk 2
      ⟨3329, 3457, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_146 :
    m5b_33b_odBoxOk 2
      ⟨3457, 3713, 128, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_147 :
    m5b_33b_odBoxOk 2
      ⟨3713, 3969, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_148 :
    m5b_33b_odBoxOk 2
      ⟨3969, 4225, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_149 :
    m5b_33b_odBoxOk 2
      ⟨4225, 4481, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_150 :
    m5b_33b_odBoxOk 2
      ⟨4481, 4737, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_151 :
    m5b_33b_odBoxOk 2
      ⟨4737, 4993, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_152 :
    m5b_33b_odBoxOk 2
      ⟨4993, 5249, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_153 :
    m5b_33b_odBoxOk 2
      ⟨5249, 5505, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_154 :
    m5b_33b_odBoxOk 2
      ⟨5505, 5761, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_155 :
    m5b_33b_odBoxOk 2
      ⟨5761, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_33b_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_33b_pPos m5b_33b_pNeg m5b_33b_pPosCol m5b_33b_pNegCol
      1021 1024 2635 2640 2000 2
      48 1
      573 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_33b_pPos m5b_33b_pNeg m5b_33b_pPosCol m5b_33b_pNegCol
      1021 1024 2635 2640 2000 2
      48 1
      3 1 (m5b_33b_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_59 <|
  hr
private theorem m5b_33b_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_33b_pPos m5b_33b_pNeg m5b_33b_pPosCol m5b_33b_pNegCol
      1021 1024 2635 2640 2000 2
      48 1
      1441 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_33b_pPos m5b_33b_pNeg m5b_33b_pPosCol m5b_33b_pNegCol
      1021 1024 2635 2640 2000 2
      48 1
      573 128 (m5b_33b_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_119 <|
  hr
private theorem m5b_33b_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_33b_pPos m5b_33b_pNeg m5b_33b_pPosCol m5b_33b_pNegCol
      1021 1024 2635 2640 2000 2
      48 1
      1441 128 m5b_33b_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_33b_od2_155 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_33b_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_33b_pPos m5b_33b_pNeg m5b_33b_pPosCol m5b_33b_pNegCol
      1021 1024 2635 2640 2000 2
      48 1
      3 1 m5b_33b_od2_boxes = true :=
  m5b_33b_od2_ok_s0 <|
  m5b_33b_od2_ok_s1 <|
  m5b_33b_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
