/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL05bCore

/-!
# Mixed Odd Chunk 2 for `[0.51805,0.5184]x[1.384437,1.385375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b5bl_05b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_05b_od2_0 :
    b5bl_05b_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_1 :
    b5bl_05b_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_2 :
    b5bl_05b_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_3 :
    b5bl_05b_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_4 :
    b5bl_05b_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_5 :
    b5bl_05b_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_6 :
    b5bl_05b_odBoxOk 2
      ⟨55, 56, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_7 :
    b5bl_05b_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_8 :
    b5bl_05b_odBoxOk 2
      ⟨113, 114, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_9 :
    b5bl_05b_odBoxOk 2
      ⟨228, 229, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_10 :
    b5bl_05b_odBoxOk 2
      ⟨229, 230, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_11 :
    b5bl_05b_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_12 :
    b5bl_05b_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_13 :
    b5bl_05b_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_14 :
    b5bl_05b_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_15 :
    b5bl_05b_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_16 :
    b5bl_05b_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_17 :
    b5bl_05b_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_18 :
    b5bl_05b_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_19 :
    b5bl_05b_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_20 :
    b5bl_05b_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_21 :
    b5bl_05b_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_22 :
    b5bl_05b_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_23 :
    b5bl_05b_odBoxOk 2
      ⟨242, 243, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_24 :
    b5bl_05b_odBoxOk 2
      ⟨243, 244, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_25 :
    b5bl_05b_odBoxOk 2
      ⟨244, 245, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_26 :
    b5bl_05b_odBoxOk 2
      ⟨245, 246, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_27 :
    b5bl_05b_odBoxOk 2
      ⟨492, 493, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_28 :
    b5bl_05b_odBoxOk 2
      ⟨493, 494, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_29 :
    b5bl_05b_odBoxOk 2
      ⟨494, 495, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_30 :
    b5bl_05b_odBoxOk 2
      ⟨495, 496, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_31 :
    b5bl_05b_odBoxOk 2
      ⟨496, 497, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_32 :
    b5bl_05b_odBoxOk 2
      ⟨497, 498, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_33 :
    b5bl_05b_odBoxOk 2
      ⟨498, 499, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_34 :
    b5bl_05b_odBoxOk 2
      ⟨499, 500, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_35 :
    b5bl_05b_odBoxOk 2
      ⟨500, 501, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_36 :
    b5bl_05b_odBoxOk 2
      ⟨501, 502, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_37 :
    b5bl_05b_odBoxOk 2
      ⟨502, 503, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_38 :
    b5bl_05b_odBoxOk 2
      ⟨503, 504, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_39 :
    b5bl_05b_odBoxOk 2
      ⟨504, 505, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_40 :
    b5bl_05b_odBoxOk 2
      ⟨505, 506, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_41 :
    b5bl_05b_odBoxOk 2
      ⟨506, 507, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_42 :
    b5bl_05b_odBoxOk 2
      ⟨507, 508, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_43 :
    b5bl_05b_odBoxOk 2
      ⟨508, 509, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_44 :
    b5bl_05b_odBoxOk 2
      ⟨509, 510, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_45 :
    b5bl_05b_odBoxOk 2
      ⟨510, 511, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_46 :
    b5bl_05b_odBoxOk 2
      ⟨511, 512, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_47 :
    b5bl_05b_odBoxOk 2
      ⟨512, 513, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_48 :
    b5bl_05b_odBoxOk 2
      ⟨513, 514, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_49 :
    b5bl_05b_odBoxOk 2
      ⟨514, 515, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_50 :
    b5bl_05b_odBoxOk 2
      ⟨515, 516, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_51 :
    b5bl_05b_odBoxOk 2
      ⟨516, 517, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_52 :
    b5bl_05b_odBoxOk 2
      ⟨517, 518, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_53 :
    b5bl_05b_odBoxOk 2
      ⟨518, 519, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_54 :
    b5bl_05b_odBoxOk 2
      ⟨519, 520, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_55 :
    b5bl_05b_odBoxOk 2
      ⟨520, 521, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_56 :
    b5bl_05b_odBoxOk 2
      ⟨521, 522, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_57 :
    b5bl_05b_odBoxOk 2
      ⟨522, 523, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_58 :
    b5bl_05b_odBoxOk 2
      ⟨523, 524, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_59 :
    b5bl_05b_odBoxOk 2
      ⟨524, 525, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_60 :
    b5bl_05b_odBoxOk 2
      ⟨525, 526, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_61 :
    b5bl_05b_odBoxOk 2
      ⟨526, 527, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_62 :
    b5bl_05b_odBoxOk 2
      ⟨527, 528, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_63 :
    b5bl_05b_odBoxOk 2
      ⟨528, 529, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_64 :
    b5bl_05b_odBoxOk 2
      ⟨529, 530, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_65 :
    b5bl_05b_odBoxOk 2
      ⟨530, 531, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_66 :
    b5bl_05b_odBoxOk 2
      ⟨531, 532, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_67 :
    b5bl_05b_odBoxOk 2
      ⟨532, 533, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_68 :
    b5bl_05b_odBoxOk 2
      ⟨533, 534, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_69 :
    b5bl_05b_odBoxOk 2
      ⟨534, 535, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_70 :
    b5bl_05b_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_71 :
    b5bl_05b_odBoxOk 2
      ⟨536, 537, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_72 :
    b5bl_05b_odBoxOk 2
      ⟨537, 538, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_73 :
    b5bl_05b_odBoxOk 2
      ⟨538, 539, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_74 :
    b5bl_05b_odBoxOk 2
      ⟨539, 540, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_75 :
    b5bl_05b_odBoxOk 2
      ⟨540, 541, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_76 :
    b5bl_05b_odBoxOk 2
      ⟨541, 542, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_77 :
    b5bl_05b_odBoxOk 2
      ⟨542, 543, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_78 :
    b5bl_05b_odBoxOk 2
      ⟨543, 544, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_79 :
    b5bl_05b_odBoxOk 2
      ⟨544, 545, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_80 :
    b5bl_05b_odBoxOk 2
      ⟨545, 546, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_81 :
    b5bl_05b_odBoxOk 2
      ⟨546, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_82 :
    b5bl_05b_odBoxOk 2
      ⟨547, 548, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_83 :
    b5bl_05b_odBoxOk 2
      ⟨548, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_84 :
    b5bl_05b_odBoxOk 2
      ⟨549, 550, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_85 :
    b5bl_05b_odBoxOk 2
      ⟨550, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_86 :
    b5bl_05b_odBoxOk 2
      ⟨551, 552, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_87 :
    b5bl_05b_odBoxOk 2
      ⟨552, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_88 :
    b5bl_05b_odBoxOk 2
      ⟨553, 554, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_89 :
    b5bl_05b_odBoxOk 2
      ⟨554, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_90 :
    b5bl_05b_odBoxOk 2
      ⟨555, 556, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_91 :
    b5bl_05b_odBoxOk 2
      ⟨556, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_92 :
    b5bl_05b_odBoxOk 2
      ⟨557, 558, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_93 :
    b5bl_05b_odBoxOk 2
      ⟨558, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_94 :
    b5bl_05b_odBoxOk 2
      ⟨559, 560, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_95 :
    b5bl_05b_odBoxOk 2
      ⟨560, 561, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_96 :
    b5bl_05b_odBoxOk 2
      ⟨561, 562, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_97 :
    b5bl_05b_odBoxOk 2
      ⟨562, 563, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_98 :
    b5bl_05b_odBoxOk 2
      ⟨563, 564, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_99 :
    b5bl_05b_odBoxOk 2
      ⟨564, 565, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_100 :
    b5bl_05b_odBoxOk 2
      ⟨565, 566, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_101 :
    b5bl_05b_odBoxOk 2
      ⟨566, 567, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_102 :
    b5bl_05b_odBoxOk 2
      ⟨567, 568, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_103 :
    b5bl_05b_odBoxOk 2
      ⟨568, 569, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_104 :
    b5bl_05b_odBoxOk 2
      ⟨1138, 1139, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_105 :
    b5bl_05b_odBoxOk 2
      ⟨1139, 1140, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_106 :
    b5bl_05b_odBoxOk 2
      ⟨1140, 1141, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_107 :
    b5bl_05b_odBoxOk 2
      ⟨1141, 1142, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_108 :
    b5bl_05b_odBoxOk 2
      ⟨1142, 1143, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_109 :
    b5bl_05b_odBoxOk 2
      ⟨1143, 1144, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_110 :
    b5bl_05b_odBoxOk 2
      ⟨1144, 1145, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_111 :
    b5bl_05b_odBoxOk 2
      ⟨1145, 1146, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_112 :
    b5bl_05b_odBoxOk 2
      ⟨1146, 1147, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_113 :
    b5bl_05b_odBoxOk 2
      ⟨1147, 1148, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_114 :
    b5bl_05b_odBoxOk 2
      ⟨1148, 1149, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_115 :
    b5bl_05b_odBoxOk 2
      ⟨1149, 1150, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_116 :
    b5bl_05b_odBoxOk 2
      ⟨1150, 1151, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_117 :
    b5bl_05b_odBoxOk 2
      ⟨1151, 1152, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_118 :
    b5bl_05b_odBoxOk 2
      ⟨1152, 1153, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_119 :
    b5bl_05b_odBoxOk 2
      ⟨1153, 1154, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_120 :
    b5bl_05b_odBoxOk 2
      ⟨1154, 1155, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_121 :
    b5bl_05b_odBoxOk 2
      ⟨1155, 1156, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_122 :
    b5bl_05b_odBoxOk 2
      ⟨1156, 1157, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_123 :
    b5bl_05b_odBoxOk 2
      ⟨1157, 1158, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_124 :
    b5bl_05b_odBoxOk 2
      ⟨1158, 1159, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_125 :
    b5bl_05b_odBoxOk 2
      ⟨1159, 1160, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_126 :
    b5bl_05b_odBoxOk 2
      ⟨1160, 1161, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_127 :
    b5bl_05b_odBoxOk 2
      ⟨1161, 1162, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_128 :
    b5bl_05b_odBoxOk 2
      ⟨1162, 1163, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_129 :
    b5bl_05b_odBoxOk 2
      ⟨1163, 1165, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_130 :
    b5bl_05b_odBoxOk 2
      ⟨1165, 1167, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_131 :
    b5bl_05b_odBoxOk 2
      ⟨1167, 1169, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_132 :
    b5bl_05b_odBoxOk 2
      ⟨1169, 1171, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_133 :
    b5bl_05b_odBoxOk 2
      ⟨1171, 1173, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_134 :
    b5bl_05b_odBoxOk 2
      ⟨1173, 1175, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_135 :
    b5bl_05b_odBoxOk 2
      ⟨1175, 1177, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_136 :
    b5bl_05b_odBoxOk 2
      ⟨1177, 1179, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_137 :
    b5bl_05b_odBoxOk 2
      ⟨1179, 1181, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_138 :
    b5bl_05b_odBoxOk 2
      ⟨1181, 1183, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_139 :
    b5bl_05b_odBoxOk 2
      ⟨1183, 1185, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_140 :
    b5bl_05b_odBoxOk 2
      ⟨1185, 1187, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_141 :
    b5bl_05b_odBoxOk 2
      ⟨1187, 1189, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_142 :
    b5bl_05b_odBoxOk 2
      ⟨1189, 1191, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_143 :
    b5bl_05b_odBoxOk 2
      ⟨1191, 1193, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_144 :
    b5bl_05b_odBoxOk 2
      ⟨1193, 1195, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_145 :
    b5bl_05b_odBoxOk 2
      ⟨1195, 1197, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_146 :
    b5bl_05b_odBoxOk 2
      ⟨1197, 1199, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_147 :
    b5bl_05b_odBoxOk 2
      ⟨1199, 1201, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_148 :
    b5bl_05b_odBoxOk 2
      ⟨1201, 1203, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_149 :
    b5bl_05b_odBoxOk 2
      ⟨1203, 1207, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_150 :
    b5bl_05b_odBoxOk 2
      ⟨1207, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_151 :
    b5bl_05b_odBoxOk 2
      ⟨1211, 1215, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_152 :
    b5bl_05b_odBoxOk 2
      ⟨1215, 1219, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_153 :
    b5bl_05b_odBoxOk 2
      ⟨1219, 1223, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_154 :
    b5bl_05b_odBoxOk 2
      ⟨1223, 1227, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_155 :
    b5bl_05b_odBoxOk 2
      ⟨1227, 1231, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_156 :
    b5bl_05b_odBoxOk 2
      ⟨1231, 1235, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_157 :
    b5bl_05b_odBoxOk 2
      ⟨1235, 1239, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_158 :
    b5bl_05b_odBoxOk 2
      ⟨1239, 1243, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_159 :
    b5bl_05b_odBoxOk 2
      ⟨1243, 1247, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_160 :
    b5bl_05b_odBoxOk 2
      ⟨1247, 1251, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_161 :
    b5bl_05b_odBoxOk 2
      ⟨1251, 1255, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_162 :
    b5bl_05b_odBoxOk 2
      ⟨1255, 1259, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_163 :
    b5bl_05b_odBoxOk 2
      ⟨1259, 1263, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_164 :
    b5bl_05b_odBoxOk 2
      ⟨1263, 1267, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_165 :
    b5bl_05b_odBoxOk 2
      ⟨1267, 1271, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_166 :
    b5bl_05b_odBoxOk 2
      ⟨1271, 1275, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_167 :
    b5bl_05b_odBoxOk 2
      ⟨1275, 1279, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_168 :
    b5bl_05b_odBoxOk 2
      ⟨1279, 1283, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_169 :
    b5bl_05b_odBoxOk 2
      ⟨1283, 1287, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_170 :
    b5bl_05b_odBoxOk 2
      ⟨1287, 1291, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_171 :
    b5bl_05b_odBoxOk 2
      ⟨1291, 1295, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_172 :
    b5bl_05b_odBoxOk 2
      ⟨1295, 1299, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_173 :
    b5bl_05b_odBoxOk 2
      ⟨1299, 1303, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_174 :
    b5bl_05b_odBoxOk 2
      ⟨1303, 1307, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_175 :
    b5bl_05b_odBoxOk 2
      ⟨1307, 1315, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_176 :
    b5bl_05b_odBoxOk 2
      ⟨1315, 1323, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_177 :
    b5bl_05b_odBoxOk 2
      ⟨1323, 1331, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_178 :
    b5bl_05b_odBoxOk 2
      ⟨1331, 1339, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_179 :
    b5bl_05b_odBoxOk 2
      ⟨1339, 1347, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_180 :
    b5bl_05b_odBoxOk 2
      ⟨1347, 1355, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_181 :
    b5bl_05b_odBoxOk 2
      ⟨1355, 1363, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_182 :
    b5bl_05b_odBoxOk 2
      ⟨1363, 1371, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_183 :
    b5bl_05b_odBoxOk 2
      ⟨1371, 1379, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_184 :
    b5bl_05b_odBoxOk 2
      ⟨1379, 1387, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_185 :
    b5bl_05b_odBoxOk 2
      ⟨1387, 1395, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_186 :
    b5bl_05b_odBoxOk 2
      ⟨1395, 1403, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_187 :
    b5bl_05b_odBoxOk 2
      ⟨1403, 1411, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_188 :
    b5bl_05b_odBoxOk 2
      ⟨1411, 1419, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_189 :
    b5bl_05b_odBoxOk 2
      ⟨1419, 1427, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_190 :
    b5bl_05b_odBoxOk 2
      ⟨1427, 1435, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_191 :
    b5bl_05b_odBoxOk 2
      ⟨1435, 1443, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_192 :
    b5bl_05b_odBoxOk 2
      ⟨1443, 1451, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_193 :
    b5bl_05b_odBoxOk 2
      ⟨1451, 1459, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_194 :
    b5bl_05b_odBoxOk 2
      ⟨1459, 1467, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_195 :
    b5bl_05b_odBoxOk 2
      ⟨1467, 1475, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_196 :
    b5bl_05b_odBoxOk 2
      ⟨1475, 1483, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_197 :
    b5bl_05b_odBoxOk 2
      ⟨1483, 1491, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_198 :
    b5bl_05b_odBoxOk 2
      ⟨1491, 1499, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_199 :
    b5bl_05b_odBoxOk 2
      ⟨1499, 1507, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_200 :
    b5bl_05b_odBoxOk 2
      ⟨1507, 1515, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_201 :
    b5bl_05b_odBoxOk 2
      ⟨1515, 1523, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_202 :
    b5bl_05b_odBoxOk 2
      ⟨1523, 1531, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_203 :
    b5bl_05b_odBoxOk 2
      ⟨1531, 1539, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_204 :
    b5bl_05b_odBoxOk 2
      ⟨1539, 1547, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_205 :
    b5bl_05b_odBoxOk 2
      ⟨1547, 1555, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_206 :
    b5bl_05b_odBoxOk 2
      ⟨1555, 1563, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_207 :
    b5bl_05b_odBoxOk 2
      ⟨1563, 1571, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_208 :
    b5bl_05b_odBoxOk 2
      ⟨1571, 1579, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_209 :
    b5bl_05b_odBoxOk 2
      ⟨1579, 1587, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_210 :
    b5bl_05b_odBoxOk 2
      ⟨1587, 1595, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_211 :
    b5bl_05b_odBoxOk 2
      ⟨1595, 1603, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_212 :
    b5bl_05b_odBoxOk 2
      ⟨1603, 1611, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_213 :
    b5bl_05b_odBoxOk 2
      ⟨1611, 1619, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_214 :
    b5bl_05b_odBoxOk 2
      ⟨1619, 1627, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_215 :
    b5bl_05b_odBoxOk 2
      ⟨1627, 1635, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_216 :
    b5bl_05b_odBoxOk 2
      ⟨1635, 1643, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_217 :
    b5bl_05b_odBoxOk 2
      ⟨1643, 1647, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_218 :
    b5bl_05b_odBoxOk 2
      ⟨1647, 1651, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_219 :
    b5bl_05b_odBoxOk 2
      ⟨1651, 1655, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_220 :
    b5bl_05b_odBoxOk 2
      ⟨1655, 1659, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_221 :
    b5bl_05b_odBoxOk 2
      ⟨1659, 1663, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_222 :
    b5bl_05b_odBoxOk 2
      ⟨1663, 1667, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_223 :
    b5bl_05b_odBoxOk 2
      ⟨1667, 1671, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_224 :
    b5bl_05b_odBoxOk 2
      ⟨1671, 1675, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_225 :
    b5bl_05b_odBoxOk 2
      ⟨1675, 1679, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_226 :
    b5bl_05b_odBoxOk 2
      ⟨1679, 1683, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_227 :
    b5bl_05b_odBoxOk 2
      ⟨1683, 1687, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_228 :
    b5bl_05b_odBoxOk 2
      ⟨1687, 1691, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_229 :
    b5bl_05b_odBoxOk 2
      ⟨1691, 1695, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_230 :
    b5bl_05b_odBoxOk 2
      ⟨1695, 1699, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_231 :
    b5bl_05b_odBoxOk 2
      ⟨1699, 1703, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_232 :
    b5bl_05b_odBoxOk 2
      ⟨1703, 1707, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_233 :
    b5bl_05b_odBoxOk 2
      ⟨1707, 1711, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_234 :
    b5bl_05b_odBoxOk 2
      ⟨1711, 1715, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_235 :
    b5bl_05b_odBoxOk 2
      ⟨1715, 1719, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_236 :
    b5bl_05b_odBoxOk 2
      ⟨1719, 1723, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_237 :
    b5bl_05b_odBoxOk 2
      ⟨1723, 1727, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_238 :
    b5bl_05b_odBoxOk 2
      ⟨1727, 1731, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_239 :
    b5bl_05b_odBoxOk 2
      ⟨1731, 1735, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_240 :
    b5bl_05b_odBoxOk 2
      ⟨1735, 1739, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_241 :
    b5bl_05b_odBoxOk 2
      ⟨1739, 1743, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_242 :
    b5bl_05b_odBoxOk 2
      ⟨1743, 1747, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_243 :
    b5bl_05b_odBoxOk 2
      ⟨1747, 1751, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_244 :
    b5bl_05b_odBoxOk 2
      ⟨1751, 1755, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_245 :
    b5bl_05b_odBoxOk 2
      ⟨1755, 1763, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_246 :
    b5bl_05b_odBoxOk 2
      ⟨1763, 1771, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_247 :
    b5bl_05b_odBoxOk 2
      ⟨1771, 1779, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_248 :
    b5bl_05b_odBoxOk 2
      ⟨1779, 1787, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_249 :
    b5bl_05b_odBoxOk 2
      ⟨1787, 1795, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_250 :
    b5bl_05b_odBoxOk 2
      ⟨1795, 1803, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_251 :
    b5bl_05b_odBoxOk 2
      ⟨1803, 1811, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_252 :
    b5bl_05b_odBoxOk 2
      ⟨1811, 1819, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_253 :
    b5bl_05b_odBoxOk 2
      ⟨1819, 1827, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_254 :
    b5bl_05b_odBoxOk 2
      ⟨1827, 1835, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_255 :
    b5bl_05b_odBoxOk 2
      ⟨1835, 1843, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_256 :
    b5bl_05b_odBoxOk 2
      ⟨1843, 1851, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_257 :
    b5bl_05b_odBoxOk 2
      ⟨1851, 1859, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_258 :
    b5bl_05b_odBoxOk 2
      ⟨1859, 1867, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_259 :
    b5bl_05b_odBoxOk 2
      ⟨1867, 1875, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_260 :
    b5bl_05b_odBoxOk 2
      ⟨1875, 1883, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_261 :
    b5bl_05b_odBoxOk 2
      ⟨1883, 1891, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_262 :
    b5bl_05b_odBoxOk 2
      ⟨1891, 1899, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_263 :
    b5bl_05b_odBoxOk 2
      ⟨1899, 1907, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_264 :
    b5bl_05b_odBoxOk 2
      ⟨1907, 1915, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_265 :
    b5bl_05b_odBoxOk 2
      ⟨1915, 1923, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_266 :
    b5bl_05b_odBoxOk 2
      ⟨1923, 1939, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_267 :
    b5bl_05b_odBoxOk 2
      ⟨1939, 1955, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_268 :
    b5bl_05b_odBoxOk 2
      ⟨1955, 1971, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_269 :
    b5bl_05b_odBoxOk 2
      ⟨1971, 1987, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_270 :
    b5bl_05b_odBoxOk 2
      ⟨1987, 2003, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_271 :
    b5bl_05b_odBoxOk 2
      ⟨2003, 2019, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_272 :
    b5bl_05b_odBoxOk 2
      ⟨2019, 2035, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_273 :
    b5bl_05b_odBoxOk 2
      ⟨2035, 2051, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_274 :
    b5bl_05b_odBoxOk 2
      ⟨2051, 2067, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_275 :
    b5bl_05b_odBoxOk 2
      ⟨2067, 2083, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_276 :
    b5bl_05b_odBoxOk 2
      ⟨2083, 2099, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_277 :
    b5bl_05b_odBoxOk 2
      ⟨2099, 2115, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_278 :
    b5bl_05b_odBoxOk 2
      ⟨2115, 2131, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_279 :
    b5bl_05b_odBoxOk 2
      ⟨2131, 2147, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_280 :
    b5bl_05b_odBoxOk 2
      ⟨2147, 2163, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_281 :
    b5bl_05b_odBoxOk 2
      ⟨2163, 2179, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_282 :
    b5bl_05b_odBoxOk 2
      ⟨2179, 2195, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_283 :
    b5bl_05b_odBoxOk 2
      ⟨2195, 2211, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_284 :
    b5bl_05b_odBoxOk 2
      ⟨2211, 2243, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_285 :
    b5bl_05b_odBoxOk 2
      ⟨2243, 2275, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_286 :
    b5bl_05b_odBoxOk 2
      ⟨2275, 2307, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_287 :
    b5bl_05b_odBoxOk 2
      ⟨2307, 2339, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_288 :
    b5bl_05b_odBoxOk 2
      ⟨2339, 2371, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_289 :
    b5bl_05b_odBoxOk 2
      ⟨2371, 2403, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_290 :
    b5bl_05b_odBoxOk 2
      ⟨2403, 2435, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_291 :
    b5bl_05b_odBoxOk 2
      ⟨2435, 2467, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_292 :
    b5bl_05b_odBoxOk 2
      ⟨2467, 2499, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_293 :
    b5bl_05b_odBoxOk 2
      ⟨2499, 2531, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_294 :
    b5bl_05b_odBoxOk 2
      ⟨2531, 2563, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_295 :
    b5bl_05b_odBoxOk 2
      ⟨2563, 2595, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_296 :
    b5bl_05b_odBoxOk 2
      ⟨2595, 2627, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_297 :
    b5bl_05b_odBoxOk 2
      ⟨2627, 2659, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_298 :
    b5bl_05b_odBoxOk 2
      ⟨2659, 2691, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_299 :
    b5bl_05b_odBoxOk 2
      ⟨2691, 2723, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_300 :
    b5bl_05b_odBoxOk 2
      ⟨2723, 2755, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_301 :
    b5bl_05b_odBoxOk 2
      ⟨2755, 2787, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_302 :
    b5bl_05b_odBoxOk 2
      ⟨2787, 2851, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_303 :
    b5bl_05b_odBoxOk 2
      ⟨2851, 2915, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_304 :
    b5bl_05b_odBoxOk 2
      ⟨2915, 2979, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_305 :
    b5bl_05b_odBoxOk 2
      ⟨2979, 3043, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_306 :
    b5bl_05b_odBoxOk 2
      ⟨3043, 3107, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_307 :
    b5bl_05b_odBoxOk 2
      ⟨3107, 3171, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_308 :
    b5bl_05b_odBoxOk 2
      ⟨3171, 3235, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_309 :
    b5bl_05b_odBoxOk 2
      ⟨3235, 3299, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_310 :
    b5bl_05b_odBoxOk 2
      ⟨3299, 3363, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_311 :
    b5bl_05b_odBoxOk 2
      ⟨3363, 3427, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_312 :
    b5bl_05b_odBoxOk 2
      ⟨3427, 3491, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_313 :
    b5bl_05b_odBoxOk 2
      ⟨3491, 3555, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_314 :
    b5bl_05b_odBoxOk 2
      ⟨3555, 3619, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_315 :
    b5bl_05b_odBoxOk 2
      ⟨3619, 3683, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_316 :
    b5bl_05b_odBoxOk 2
      ⟨3683, 3747, 256, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_317 :
    b5bl_05b_odBoxOk 2
      ⟨3747, 3811, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_318 :
    b5bl_05b_odBoxOk 2
      ⟨3811, 3875, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_319 :
    b5bl_05b_odBoxOk 2
      ⟨3875, 3939, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_320 :
    b5bl_05b_odBoxOk 2
      ⟨3939, 4003, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_321 :
    b5bl_05b_odBoxOk 2
      ⟨4003, 4067, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_322 :
    b5bl_05b_odBoxOk 2
      ⟨4067, 4195, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_323 :
    b5bl_05b_odBoxOk 2
      ⟨4195, 4323, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_324 :
    b5bl_05b_odBoxOk 2
      ⟨4323, 4451, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_325 :
    b5bl_05b_odBoxOk 2
      ⟨4451, 4579, 256, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_326 :
    b5bl_05b_odBoxOk 2
      ⟨4579, 4707, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_327 :
    b5bl_05b_odBoxOk 2
      ⟨4707, 4835, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_328 :
    b5bl_05b_odBoxOk 2
      ⟨4835, 4963, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_329 :
    b5bl_05b_odBoxOk 2
      ⟨4963, 5091, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_330 :
    b5bl_05b_odBoxOk 2
      ⟨5091, 5219, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_331 :
    b5bl_05b_odBoxOk 2
      ⟨5219, 5347, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_332 :
    b5bl_05b_odBoxOk 2
      ⟨5347, 5475, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_333 :
    b5bl_05b_odBoxOk 2
      ⟨5475, 5603, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_334 :
    b5bl_05b_odBoxOk 2
      ⟨5603, 5731, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_335 :
    b5bl_05b_odBoxOk 2
      ⟨5731, 5859, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_336 :
    b5bl_05b_odBoxOk 2
      ⟨5859, 5987, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_337 :
    b5bl_05b_odBoxOk 2
      ⟨5987, 6115, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_338 :
    b5bl_05b_odBoxOk 2
      ⟨6115, 6243, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_339 :
    b5bl_05b_odBoxOk 2
      ⟨6243, 6371, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_340 :
    b5bl_05b_odBoxOk 2
      ⟨6371, 6499, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_341 :
    b5bl_05b_odBoxOk 2
      ⟨6499, 6755, 256, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_342 :
    b5bl_05b_odBoxOk 2
      ⟨6755, 7011, 256, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_343 :
    b5bl_05b_odBoxOk 2
      ⟨7011, 7267, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_344 :
    b5bl_05b_odBoxOk 2
      ⟨7267, 7523, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_345 :
    b5bl_05b_odBoxOk 2
      ⟨7523, 7779, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_346 :
    b5bl_05b_odBoxOk 2
      ⟨7779, 8035, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_347 :
    b5bl_05b_odBoxOk 2
      ⟨8035, 8291, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_348 :
    b5bl_05b_odBoxOk 2
      ⟨8291, 8547, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_349 :
    b5bl_05b_odBoxOk 2
      ⟨8547, 8803, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_350 :
    b5bl_05b_odBoxOk 2
      ⟨8803, 9059, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_351 :
    b5bl_05b_odBoxOk 2
      ⟨9059, 9315, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_352 :
    b5bl_05b_odBoxOk 2
      ⟨9315, 9571, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_353 :
    b5bl_05b_odBoxOk 2
      ⟨9571, 9827, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_354 :
    b5bl_05b_odBoxOk 2
      ⟨9827, 10083, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_355 :
    b5bl_05b_odBoxOk 2
      ⟨10083, 10339, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_356 :
    b5bl_05b_odBoxOk 2
      ⟨10339, 10595, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_357 :
    b5bl_05b_odBoxOk 2
      ⟨10595, 10851, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_358 :
    b5bl_05b_odBoxOk 2
      ⟨10851, 11107, 256, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_359 :
    b5bl_05b_odBoxOk 2
      ⟨11107, 11619, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_360 :
    b5bl_05b_odBoxOk 2
      ⟨23238, 23907, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_361 :
    b5bl_05b_odBoxOk 2
      ⟨23907, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_05b_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_pPos b5bl_05b_pNeg b5bl_05b_pPosCol b5bl_05b_pNegCol
      41444 41472 110755 110830 80000 2
      48 1
      525 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_pPos b5bl_05b_pNeg b5bl_05b_pPosCol b5bl_05b_pNegCol
      41444 41472 110755 110830 80000 2
      48 1
      3 1 (b5bl_05b_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_59 <|
  hr
private theorem b5bl_05b_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_pPos b5bl_05b_pNeg b5bl_05b_pPosCol b5bl_05b_pNegCol
      41444 41472 110755 110830 80000 2
      48 1
      1154 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_pPos b5bl_05b_pNeg b5bl_05b_pPosCol b5bl_05b_pNegCol
      41444 41472 110755 110830 80000 2
      48 1
      525 128 (b5bl_05b_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_119 <|
  hr
private theorem b5bl_05b_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_pPos b5bl_05b_pNeg b5bl_05b_pPosCol b5bl_05b_pNegCol
      41444 41472 110755 110830 80000 2
      48 1
      1347 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_pPos b5bl_05b_pNeg b5bl_05b_pPosCol b5bl_05b_pNegCol
      41444 41472 110755 110830 80000 2
      48 1
      1154 256 (b5bl_05b_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_179 <|
  hr
private theorem b5bl_05b_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_pPos b5bl_05b_pNeg b5bl_05b_pPosCol b5bl_05b_pNegCol
      41444 41472 110755 110830 80000 2
      48 1
      1735 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_pPos b5bl_05b_pNeg b5bl_05b_pPosCol b5bl_05b_pNegCol
      41444 41472 110755 110830 80000 2
      48 1
      1347 256 (b5bl_05b_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_239 <|
  hr
private theorem b5bl_05b_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_pPos b5bl_05b_pNeg b5bl_05b_pPosCol b5bl_05b_pNegCol
      41444 41472 110755 110830 80000 2
      48 1
      2723 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_pPos b5bl_05b_pNeg b5bl_05b_pPosCol b5bl_05b_pNegCol
      41444 41472 110755 110830 80000 2
      48 1
      1735 256 (b5bl_05b_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_299 <|
  hr
private theorem b5bl_05b_od2_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_pPos b5bl_05b_pNeg b5bl_05b_pPosCol b5bl_05b_pNegCol
      41444 41472 110755 110830 80000 2
      48 1
      11619 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_pPos b5bl_05b_pNeg b5bl_05b_pPosCol b5bl_05b_pNegCol
      41444 41472 110755 110830 80000 2
      48 1
      2723 256 (b5bl_05b_od2_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_359 <|
  hr
private theorem b5bl_05b_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_pPos b5bl_05b_pNeg b5bl_05b_pPosCol b5bl_05b_pNegCol
      41444 41472 110755 110830 80000 2
      48 1
      11619 256 b5bl_05b_od2_boxes_c6 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_05b_od2_361 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bl_05b_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_05b_pPos b5bl_05b_pNeg b5bl_05b_pPosCol b5bl_05b_pNegCol
      41444 41472 110755 110830 80000 2
      48 1
      3 1 b5bl_05b_od2_boxes = true :=
  b5bl_05b_od2_ok_s0 <|
  b5bl_05b_od2_ok_s1 <|
  b5bl_05b_od2_ok_s2 <|
  b5bl_05b_od2_ok_s3 <|
  b5bl_05b_od2_ok_s4 <|
  b5bl_05b_od2_ok_s5 <|
  b5bl_05b_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
