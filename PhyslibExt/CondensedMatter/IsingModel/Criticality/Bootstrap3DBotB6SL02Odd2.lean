/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL02Core

/-!
# Mixed Odd Chunk 2 for `[0.51805,0.5184]x[1.3965,1.39675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6sl_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_02_od2_0 :
    b6sl_02_odBoxOk 2
      ⟨24, 25, 8, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_1 :
    b6sl_02_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_2 :
    b6sl_02_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_3 :
    b6sl_02_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_4 :
    b6sl_02_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_5 :
    b6sl_02_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_6 :
    b6sl_02_odBoxOk 2
      ⟨55, 56, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_7 :
    b6sl_02_odBoxOk 2
      ⟨112, 113, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_8 :
    b6sl_02_odBoxOk 2
      ⟨113, 114, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_9 :
    b6sl_02_odBoxOk 2
      ⟨114, 115, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_10 :
    b6sl_02_odBoxOk 2
      ⟨115, 116, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_11 :
    b6sl_02_odBoxOk 2
      ⟨232, 233, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_12 :
    b6sl_02_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_13 :
    b6sl_02_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_14 :
    b6sl_02_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_15 :
    b6sl_02_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_16 :
    b6sl_02_odBoxOk 2
      ⟨237, 238, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_17 :
    b6sl_02_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_18 :
    b6sl_02_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_19 :
    b6sl_02_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_20 :
    b6sl_02_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_21 :
    b6sl_02_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_22 :
    b6sl_02_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_23 :
    b6sl_02_odBoxOk 2
      ⟨244, 245, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_24 :
    b6sl_02_odBoxOk 2
      ⟨245, 246, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_25 :
    b6sl_02_odBoxOk 2
      ⟨246, 247, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_26 :
    b6sl_02_odBoxOk 2
      ⟨494, 495, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_27 :
    b6sl_02_odBoxOk 2
      ⟨495, 496, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_28 :
    b6sl_02_odBoxOk 2
      ⟨496, 497, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_29 :
    b6sl_02_odBoxOk 2
      ⟨497, 498, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_30 :
    b6sl_02_odBoxOk 2
      ⟨498, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_31 :
    b6sl_02_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_32 :
    b6sl_02_odBoxOk 2
      ⟨500, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_33 :
    b6sl_02_odBoxOk 2
      ⟨501, 502, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_34 :
    b6sl_02_odBoxOk 2
      ⟨502, 503, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_35 :
    b6sl_02_odBoxOk 2
      ⟨503, 504, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_36 :
    b6sl_02_odBoxOk 2
      ⟨504, 505, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_37 :
    b6sl_02_odBoxOk 2
      ⟨505, 506, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_38 :
    b6sl_02_odBoxOk 2
      ⟨506, 507, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_39 :
    b6sl_02_odBoxOk 2
      ⟨507, 508, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_40 :
    b6sl_02_odBoxOk 2
      ⟨1016, 1017, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_41 :
    b6sl_02_odBoxOk 2
      ⟨1017, 1018, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_42 :
    b6sl_02_odBoxOk 2
      ⟨1018, 1019, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_43 :
    b6sl_02_odBoxOk 2
      ⟨1019, 1020, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_44 :
    b6sl_02_odBoxOk 2
      ⟨1020, 1021, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_45 :
    b6sl_02_odBoxOk 2
      ⟨1021, 1022, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_46 :
    b6sl_02_odBoxOk 2
      ⟨1022, 1023, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_47 :
    b6sl_02_odBoxOk 2
      ⟨1023, 1024, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_48 :
    b6sl_02_odBoxOk 2
      ⟨1024, 1025, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_49 :
    b6sl_02_odBoxOk 2
      ⟨1025, 1026, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_50 :
    b6sl_02_odBoxOk 2
      ⟨1026, 1027, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_51 :
    b6sl_02_odBoxOk 2
      ⟨1027, 1028, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_52 :
    b6sl_02_odBoxOk 2
      ⟨1028, 1029, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_53 :
    b6sl_02_odBoxOk 2
      ⟨1029, 1030, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_54 :
    b6sl_02_odBoxOk 2
      ⟨1030, 1031, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_55 :
    b6sl_02_odBoxOk 2
      ⟨1031, 1032, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_56 :
    b6sl_02_odBoxOk 2
      ⟨1032, 1033, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_57 :
    b6sl_02_odBoxOk 2
      ⟨1033, 1034, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_58 :
    b6sl_02_odBoxOk 2
      ⟨1034, 1035, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_59 :
    b6sl_02_odBoxOk 2
      ⟨1035, 1036, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_60 :
    b6sl_02_odBoxOk 2
      ⟨518, 519, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_61 :
    b6sl_02_odBoxOk 2
      ⟨519, 520, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_62 :
    b6sl_02_odBoxOk 2
      ⟨520, 521, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_63 :
    b6sl_02_odBoxOk 2
      ⟨521, 522, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_64 :
    b6sl_02_odBoxOk 2
      ⟨522, 523, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_65 :
    b6sl_02_odBoxOk 2
      ⟨523, 524, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_66 :
    b6sl_02_odBoxOk 2
      ⟨524, 525, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_67 :
    b6sl_02_odBoxOk 2
      ⟨525, 526, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_68 :
    b6sl_02_odBoxOk 2
      ⟨526, 527, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_69 :
    b6sl_02_odBoxOk 2
      ⟨527, 528, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_70 :
    b6sl_02_odBoxOk 2
      ⟨528, 529, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_71 :
    b6sl_02_odBoxOk 2
      ⟨529, 530, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_72 :
    b6sl_02_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_73 :
    b6sl_02_odBoxOk 2
      ⟨531, 532, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_74 :
    b6sl_02_odBoxOk 2
      ⟨532, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_75 :
    b6sl_02_odBoxOk 2
      ⟨533, 534, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_76 :
    b6sl_02_odBoxOk 2
      ⟨534, 535, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_77 :
    b6sl_02_odBoxOk 2
      ⟨535, 536, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_78 :
    b6sl_02_odBoxOk 2
      ⟨536, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_79 :
    b6sl_02_odBoxOk 2
      ⟨537, 538, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_80 :
    b6sl_02_odBoxOk 2
      ⟨538, 539, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_81 :
    b6sl_02_odBoxOk 2
      ⟨539, 540, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_82 :
    b6sl_02_odBoxOk 2
      ⟨540, 541, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_83 :
    b6sl_02_odBoxOk 2
      ⟨541, 542, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_84 :
    b6sl_02_odBoxOk 2
      ⟨542, 543, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_85 :
    b6sl_02_odBoxOk 2
      ⟨543, 544, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_86 :
    b6sl_02_odBoxOk 2
      ⟨544, 545, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_87 :
    b6sl_02_odBoxOk 2
      ⟨545, 546, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_88 :
    b6sl_02_odBoxOk 2
      ⟨546, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_89 :
    b6sl_02_odBoxOk 2
      ⟨547, 548, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_90 :
    b6sl_02_odBoxOk 2
      ⟨548, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_91 :
    b6sl_02_odBoxOk 2
      ⟨549, 550, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_92 :
    b6sl_02_odBoxOk 2
      ⟨550, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_93 :
    b6sl_02_odBoxOk 2
      ⟨551, 552, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_94 :
    b6sl_02_odBoxOk 2
      ⟨552, 553, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_95 :
    b6sl_02_odBoxOk 2
      ⟨553, 554, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_96 :
    b6sl_02_odBoxOk 2
      ⟨554, 555, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_97 :
    b6sl_02_odBoxOk 2
      ⟨555, 556, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_98 :
    b6sl_02_odBoxOk 2
      ⟨556, 557, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_99 :
    b6sl_02_odBoxOk 2
      ⟨557, 558, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_100 :
    b6sl_02_odBoxOk 2
      ⟨558, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_101 :
    b6sl_02_odBoxOk 2
      ⟨559, 560, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_102 :
    b6sl_02_odBoxOk 2
      ⟨560, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_103 :
    b6sl_02_odBoxOk 2
      ⟨561, 562, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_104 :
    b6sl_02_odBoxOk 2
      ⟨562, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_105 :
    b6sl_02_odBoxOk 2
      ⟨563, 564, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_106 :
    b6sl_02_odBoxOk 2
      ⟨564, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_107 :
    b6sl_02_odBoxOk 2
      ⟨565, 566, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_108 :
    b6sl_02_odBoxOk 2
      ⟨566, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_109 :
    b6sl_02_odBoxOk 2
      ⟨567, 568, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_110 :
    b6sl_02_odBoxOk 2
      ⟨568, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_111 :
    b6sl_02_odBoxOk 2
      ⟨569, 570, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_112 :
    b6sl_02_odBoxOk 2
      ⟨570, 571, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_113 :
    b6sl_02_odBoxOk 2
      ⟨571, 572, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_114 :
    b6sl_02_odBoxOk 2
      ⟨572, 573, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_115 :
    b6sl_02_odBoxOk 2
      ⟨573, 574, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_116 :
    b6sl_02_odBoxOk 2
      ⟨574, 575, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_117 :
    b6sl_02_odBoxOk 2
      ⟨575, 576, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_118 :
    b6sl_02_odBoxOk 2
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_119 :
    b6sl_02_odBoxOk 2
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_120 :
    b6sl_02_odBoxOk 2
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_121 :
    b6sl_02_odBoxOk 2
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_122 :
    b6sl_02_odBoxOk 2
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_123 :
    b6sl_02_odBoxOk 2
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_124 :
    b6sl_02_odBoxOk 2
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_125 :
    b6sl_02_odBoxOk 2
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_126 :
    b6sl_02_odBoxOk 2
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_127 :
    b6sl_02_odBoxOk 2
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_128 :
    b6sl_02_odBoxOk 2
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_129 :
    b6sl_02_odBoxOk 2
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_130 :
    b6sl_02_odBoxOk 2
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_131 :
    b6sl_02_odBoxOk 2
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_132 :
    b6sl_02_odBoxOk 2
      ⟨590, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_133 :
    b6sl_02_odBoxOk 2
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_134 :
    b6sl_02_odBoxOk 2
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_135 :
    b6sl_02_odBoxOk 2
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_136 :
    b6sl_02_odBoxOk 2
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_137 :
    b6sl_02_odBoxOk 2
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_138 :
    b6sl_02_odBoxOk 2
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_139 :
    b6sl_02_odBoxOk 2
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_140 :
    b6sl_02_odBoxOk 2
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_141 :
    b6sl_02_odBoxOk 2
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_142 :
    b6sl_02_odBoxOk 2
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_143 :
    b6sl_02_odBoxOk 2
      ⟨601, 602, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_144 :
    b6sl_02_odBoxOk 2
      ⟨602, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_145 :
    b6sl_02_odBoxOk 2
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_146 :
    b6sl_02_odBoxOk 2
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_147 :
    b6sl_02_odBoxOk 2
      ⟨605, 606, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_148 :
    b6sl_02_odBoxOk 2
      ⟨606, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_149 :
    b6sl_02_odBoxOk 2
      ⟨607, 608, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_150 :
    b6sl_02_odBoxOk 2
      ⟨608, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_151 :
    b6sl_02_odBoxOk 2
      ⟨609, 610, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_152 :
    b6sl_02_odBoxOk 2
      ⟨610, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_153 :
    b6sl_02_odBoxOk 2
      ⟨611, 612, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_154 :
    b6sl_02_odBoxOk 2
      ⟨612, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_155 :
    b6sl_02_odBoxOk 2
      ⟨613, 614, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_156 :
    b6sl_02_odBoxOk 2
      ⟨614, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_157 :
    b6sl_02_odBoxOk 2
      ⟨615, 616, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_158 :
    b6sl_02_odBoxOk 2
      ⟨616, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_159 :
    b6sl_02_odBoxOk 2
      ⟨617, 618, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_160 :
    b6sl_02_odBoxOk 2
      ⟨618, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_161 :
    b6sl_02_odBoxOk 2
      ⟨619, 620, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_162 :
    b6sl_02_odBoxOk 2
      ⟨620, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_163 :
    b6sl_02_odBoxOk 2
      ⟨621, 622, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_164 :
    b6sl_02_odBoxOk 2
      ⟨311, 312, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_165 :
    b6sl_02_odBoxOk 2
      ⟨312, 313, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_166 :
    b6sl_02_odBoxOk 2
      ⟨313, 314, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_167 :
    b6sl_02_odBoxOk 2
      ⟨314, 315, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_168 :
    b6sl_02_odBoxOk 2
      ⟨315, 316, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_169 :
    b6sl_02_odBoxOk 2
      ⟨316, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_170 :
    b6sl_02_odBoxOk 2
      ⟨317, 318, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_171 :
    b6sl_02_odBoxOk 2
      ⟨318, 319, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_172 :
    b6sl_02_odBoxOk 2
      ⟨319, 320, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_173 :
    b6sl_02_odBoxOk 2
      ⟨320, 321, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_174 :
    b6sl_02_odBoxOk 2
      ⟨321, 322, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_175 :
    b6sl_02_odBoxOk 2
      ⟨322, 323, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_176 :
    b6sl_02_odBoxOk 2
      ⟨323, 324, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_177 :
    b6sl_02_odBoxOk 2
      ⟨324, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_178 :
    b6sl_02_odBoxOk 2
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_179 :
    b6sl_02_odBoxOk 2
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_180 :
    b6sl_02_odBoxOk 2
      ⟨327, 328, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_181 :
    b6sl_02_odBoxOk 2
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_182 :
    b6sl_02_odBoxOk 2
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_183 :
    b6sl_02_odBoxOk 2
      ⟨330, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_184 :
    b6sl_02_odBoxOk 2
      ⟨331, 332, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_185 :
    b6sl_02_odBoxOk 2
      ⟨332, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_186 :
    b6sl_02_odBoxOk 2
      ⟨333, 334, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_187 :
    b6sl_02_odBoxOk 2
      ⟨334, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_188 :
    b6sl_02_odBoxOk 2
      ⟨335, 336, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_189 :
    b6sl_02_odBoxOk 2
      ⟨336, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_190 :
    b6sl_02_odBoxOk 2
      ⟨337, 338, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_191 :
    b6sl_02_odBoxOk 2
      ⟨338, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_192 :
    b6sl_02_odBoxOk 2
      ⟨339, 340, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_193 :
    b6sl_02_odBoxOk 2
      ⟨340, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_194 :
    b6sl_02_odBoxOk 2
      ⟨341, 342, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_195 :
    b6sl_02_odBoxOk 2
      ⟨342, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_196 :
    b6sl_02_odBoxOk 2
      ⟨343, 344, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_197 :
    b6sl_02_odBoxOk 2
      ⟨344, 345, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_198 :
    b6sl_02_odBoxOk 2
      ⟨345, 346, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_199 :
    b6sl_02_odBoxOk 2
      ⟨173, 174, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_200 :
    b6sl_02_odBoxOk 2
      ⟨174, 175, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_201 :
    b6sl_02_odBoxOk 2
      ⟨175, 176, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_202 :
    b6sl_02_odBoxOk 2
      ⟨176, 177, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_203 :
    b6sl_02_odBoxOk 2
      ⟨177, 178, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_204 :
    b6sl_02_odBoxOk 2
      ⟨178, 179, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_205 :
    b6sl_02_odBoxOk 2
      ⟨179, 180, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_206 :
    b6sl_02_odBoxOk 2
      ⟨180, 181, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_207 :
    b6sl_02_odBoxOk 2
      ⟨181, 182, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_208 :
    b6sl_02_odBoxOk 2
      ⟨182, 183, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_209 :
    b6sl_02_odBoxOk 2
      ⟨183, 184, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_210 :
    b6sl_02_odBoxOk 2
      ⟨184, 185, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_211 :
    b6sl_02_odBoxOk 2
      ⟨185, 186, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_212 :
    b6sl_02_odBoxOk 2
      ⟨186, 187, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_213 :
    b6sl_02_odBoxOk 2
      ⟨187, 188, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_214 :
    b6sl_02_odBoxOk 2
      ⟨188, 189, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_215 :
    b6sl_02_odBoxOk 2
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_216 :
    b6sl_02_odBoxOk 2
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_217 :
    b6sl_02_odBoxOk 2
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_218 :
    b6sl_02_odBoxOk 2
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_219 :
    b6sl_02_odBoxOk 2
      ⟨193, 194, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_220 :
    b6sl_02_odBoxOk 2
      ⟨194, 195, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_221 :
    b6sl_02_odBoxOk 2
      ⟨195, 196, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_222 :
    b6sl_02_odBoxOk 2
      ⟨196, 197, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_223 :
    b6sl_02_odBoxOk 2
      ⟨197, 198, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_224 :
    b6sl_02_odBoxOk 2
      ⟨198, 199, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_225 :
    b6sl_02_odBoxOk 2
      ⟨199, 200, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_226 :
    b6sl_02_odBoxOk 2
      ⟨200, 201, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_227 :
    b6sl_02_odBoxOk 2
      ⟨201, 202, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_228 :
    b6sl_02_odBoxOk 2
      ⟨202, 203, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_229 :
    b6sl_02_odBoxOk 2
      ⟨203, 204, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_230 :
    b6sl_02_odBoxOk 2
      ⟨204, 205, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_231 :
    b6sl_02_odBoxOk 2
      ⟨410, 411, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_232 :
    b6sl_02_odBoxOk 2
      ⟨411, 412, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_233 :
    b6sl_02_odBoxOk 2
      ⟨412, 413, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_234 :
    b6sl_02_odBoxOk 2
      ⟨413, 414, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_235 :
    b6sl_02_odBoxOk 2
      ⟨414, 415, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_236 :
    b6sl_02_odBoxOk 2
      ⟨415, 416, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_237 :
    b6sl_02_odBoxOk 2
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_238 :
    b6sl_02_odBoxOk 2
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_239 :
    b6sl_02_odBoxOk 2
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_240 :
    b6sl_02_odBoxOk 2
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_241 :
    b6sl_02_odBoxOk 2
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_242 :
    b6sl_02_odBoxOk 2
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_243 :
    b6sl_02_odBoxOk 2
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_244 :
    b6sl_02_odBoxOk 2
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_245 :
    b6sl_02_odBoxOk 2
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_246 :
    b6sl_02_odBoxOk 2
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_247 :
    b6sl_02_odBoxOk 2
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_248 :
    b6sl_02_odBoxOk 2
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_249 :
    b6sl_02_odBoxOk 2
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_250 :
    b6sl_02_odBoxOk 2
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_251 :
    b6sl_02_odBoxOk 2
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_252 :
    b6sl_02_odBoxOk 2
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_253 :
    b6sl_02_odBoxOk 2
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_254 :
    b6sl_02_odBoxOk 2
      ⟨433, 434, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_255 :
    b6sl_02_odBoxOk 2
      ⟨434, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_256 :
    b6sl_02_odBoxOk 2
      ⟨435, 436, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_257 :
    b6sl_02_odBoxOk 2
      ⟨436, 437, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_258 :
    b6sl_02_odBoxOk 2
      ⟨437, 438, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_259 :
    b6sl_02_odBoxOk 2
      ⟨438, 439, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_260 :
    b6sl_02_odBoxOk 2
      ⟨439, 440, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_261 :
    b6sl_02_odBoxOk 2
      ⟨440, 441, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_262 :
    b6sl_02_odBoxOk 2
      ⟨441, 442, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_263 :
    b6sl_02_odBoxOk 2
      ⟨442, 443, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_264 :
    b6sl_02_odBoxOk 2
      ⟨443, 444, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_265 :
    b6sl_02_odBoxOk 2
      ⟨444, 445, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_266 :
    b6sl_02_odBoxOk 2
      ⟨445, 446, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_267 :
    b6sl_02_odBoxOk 2
      ⟨446, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_268 :
    b6sl_02_odBoxOk 2
      ⟨447, 448, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_269 :
    b6sl_02_odBoxOk 2
      ⟨448, 449, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_270 :
    b6sl_02_odBoxOk 2
      ⟨449, 450, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_271 :
    b6sl_02_odBoxOk 2
      ⟨225, 226, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_272 :
    b6sl_02_odBoxOk 2
      ⟨226, 227, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_273 :
    b6sl_02_odBoxOk 2
      ⟨227, 228, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_274 :
    b6sl_02_odBoxOk 2
      ⟨228, 229, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_275 :
    b6sl_02_odBoxOk 2
      ⟨229, 230, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_276 :
    b6sl_02_odBoxOk 2
      ⟨230, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_277 :
    b6sl_02_odBoxOk 2
      ⟨231, 232, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_278 :
    b6sl_02_odBoxOk 2
      ⟨232, 233, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_279 :
    b6sl_02_odBoxOk 2
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_280 :
    b6sl_02_odBoxOk 2
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_281 :
    b6sl_02_odBoxOk 2
      ⟨235, 236, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_282 :
    b6sl_02_odBoxOk 2
      ⟨236, 237, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_283 :
    b6sl_02_odBoxOk 2
      ⟨237, 238, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_284 :
    b6sl_02_odBoxOk 2
      ⟨238, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_285 :
    b6sl_02_odBoxOk 2
      ⟨239, 240, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_286 :
    b6sl_02_odBoxOk 2
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_287 :
    b6sl_02_odBoxOk 2
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_288 :
    b6sl_02_odBoxOk 2
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_289 :
    b6sl_02_odBoxOk 2
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_290 :
    b6sl_02_odBoxOk 2
      ⟨122, 123, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_291 :
    b6sl_02_odBoxOk 2
      ⟨123, 124, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_292 :
    b6sl_02_odBoxOk 2
      ⟨124, 125, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_293 :
    b6sl_02_odBoxOk 2
      ⟨125, 126, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_294 :
    b6sl_02_odBoxOk 2
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_295 :
    b6sl_02_odBoxOk 2
      ⟨127, 128, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_296 :
    b6sl_02_odBoxOk 2
      ⟨128, 129, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_297 :
    b6sl_02_odBoxOk 2
      ⟨129, 130, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_298 :
    b6sl_02_odBoxOk 2
      ⟨130, 131, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_299 :
    b6sl_02_odBoxOk 2
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_300 :
    b6sl_02_odBoxOk 2
      ⟨132, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_301 :
    b6sl_02_odBoxOk 2
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_302 :
    b6sl_02_odBoxOk 2
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_303 :
    b6sl_02_odBoxOk 2
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_304 :
    b6sl_02_odBoxOk 2
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_305 :
    b6sl_02_odBoxOk 2
      ⟨137, 138, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_306 :
    b6sl_02_odBoxOk 2
      ⟨138, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_307 :
    b6sl_02_odBoxOk 2
      ⟨139, 141, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_308 :
    b6sl_02_odBoxOk 2
      ⟨141, 143, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_309 :
    b6sl_02_odBoxOk 2
      ⟨143, 145, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_310 :
    b6sl_02_odBoxOk 2
      ⟨145, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_311 :
    b6sl_02_odBoxOk 2
      ⟨147, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_312 :
    b6sl_02_odBoxOk 2
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_313 :
    b6sl_02_odBoxOk 2
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_314 :
    b6sl_02_odBoxOk 2
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_315 :
    b6sl_02_odBoxOk 2
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_316 :
    b6sl_02_odBoxOk 2
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_317 :
    b6sl_02_odBoxOk 2
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_318 :
    b6sl_02_odBoxOk 2
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_319 :
    b6sl_02_odBoxOk 2
      ⟨163, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_320 :
    b6sl_02_odBoxOk 2
      ⟨165, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_321 :
    b6sl_02_odBoxOk 2
      ⟨167, 169, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_322 :
    b6sl_02_odBoxOk 2
      ⟨169, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_323 :
    b6sl_02_odBoxOk 2
      ⟨171, 175, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_324 :
    b6sl_02_odBoxOk 2
      ⟨175, 179, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_325 :
    b6sl_02_odBoxOk 2
      ⟨179, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_326 :
    b6sl_02_odBoxOk 2
      ⟨183, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_327 :
    b6sl_02_odBoxOk 2
      ⟨187, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_328 :
    b6sl_02_odBoxOk 2
      ⟨191, 195, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_329 :
    b6sl_02_odBoxOk 2
      ⟨195, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_330 :
    b6sl_02_odBoxOk 2
      ⟨199, 203, 16, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_331 :
    b6sl_02_odBoxOk 2
      ⟨203, 207, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_332 :
    b6sl_02_odBoxOk 2
      ⟨207, 211, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_333 :
    b6sl_02_odBoxOk 2
      ⟨211, 215, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_334 :
    b6sl_02_odBoxOk 2
      ⟨215, 219, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_335 :
    b6sl_02_odBoxOk 2
      ⟨219, 223, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_336 :
    b6sl_02_odBoxOk 2
      ⟨223, 227, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_337 :
    b6sl_02_odBoxOk 2
      ⟨227, 231, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_338 :
    b6sl_02_odBoxOk 2
      ⟨231, 235, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_339 :
    b6sl_02_odBoxOk 2
      ⟨235, 243, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_340 :
    b6sl_02_odBoxOk 2
      ⟨243, 251, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_341 :
    b6sl_02_odBoxOk 2
      ⟨251, 259, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_342 :
    b6sl_02_odBoxOk 2
      ⟨259, 267, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_343 :
    b6sl_02_odBoxOk 2
      ⟨267, 275, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_344 :
    b6sl_02_odBoxOk 2
      ⟨275, 283, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_345 :
    b6sl_02_odBoxOk 2
      ⟨283, 291, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_346 :
    b6sl_02_odBoxOk 2
      ⟨291, 299, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_347 :
    b6sl_02_odBoxOk 2
      ⟨299, 307, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_348 :
    b6sl_02_odBoxOk 2
      ⟨307, 315, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_349 :
    b6sl_02_odBoxOk 2
      ⟨315, 323, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_350 :
    b6sl_02_odBoxOk 2
      ⟨323, 331, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_351 :
    b6sl_02_odBoxOk 2
      ⟨331, 339, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_352 :
    b6sl_02_odBoxOk 2
      ⟨339, 347, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_353 :
    b6sl_02_odBoxOk 2
      ⟨347, 355, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_354 :
    b6sl_02_odBoxOk 2
      ⟨355, 363, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_355 :
    b6sl_02_odBoxOk 2
      ⟨363, 379, 16, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_356 :
    b6sl_02_odBoxOk 2
      ⟨379, 395, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_357 :
    b6sl_02_odBoxOk 2
      ⟨395, 411, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_358 :
    b6sl_02_odBoxOk 2
      ⟨411, 427, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_359 :
    b6sl_02_odBoxOk 2
      ⟨427, 443, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_360 :
    b6sl_02_odBoxOk 2
      ⟨443, 459, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_361 :
    b6sl_02_odBoxOk 2
      ⟨459, 475, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_362 :
    b6sl_02_odBoxOk 2
      ⟨475, 491, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_363 :
    b6sl_02_odBoxOk 2
      ⟨491, 507, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_364 :
    b6sl_02_odBoxOk 2
      ⟨507, 523, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_365 :
    b6sl_02_odBoxOk 2
      ⟨523, 539, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_366 :
    b6sl_02_odBoxOk 2
      ⟨539, 555, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_367 :
    b6sl_02_odBoxOk 2
      ⟨555, 571, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_368 :
    b6sl_02_odBoxOk 2
      ⟨571, 587, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_369 :
    b6sl_02_odBoxOk 2
      ⟨587, 603, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_370 :
    b6sl_02_odBoxOk 2
      ⟨603, 635, 16, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_371 :
    b6sl_02_odBoxOk 2
      ⟨635, 667, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_372 :
    b6sl_02_odBoxOk 2
      ⟨667, 699, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_373 :
    b6sl_02_odBoxOk 2
      ⟨699, 731, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_374 :
    b6sl_02_odBoxOk 2
      ⟨731, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 2
      48 1
      1036 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 2
      48 1
      3 1 (b6sl_02_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_59 <|
  hr
private theorem b6sl_02_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 2
      48 1
      578 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 2
      48 1
      1036 256 (b6sl_02_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_119 <|
  hr
private theorem b6sl_02_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 2
      48 1
      327 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 2
      48 1
      578 128 (b6sl_02_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_179 <|
  hr
private theorem b6sl_02_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 2
      48 1
      419 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 2
      48 1
      327 64 (b6sl_02_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_239 <|
  hr
private theorem b6sl_02_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 2
      48 1
      132 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 2
      48 1
      419 64 (b6sl_02_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_299 <|
  hr
private theorem b6sl_02_od2_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 2
      48 1
      443 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 2
      48 1
      132 16 (b6sl_02_od2_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_359 <|
  hr
private theorem b6sl_02_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 2
      48 1
      443 16 b6sl_02_od2_boxes_c6 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od2_374 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sl_02_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 2
      48 1
      3 1 b6sl_02_od2_boxes = true :=
  b6sl_02_od2_ok_s0 <|
  b6sl_02_od2_ok_s1 <|
  b6sl_02_od2_ok_s2 <|
  b6sl_02_od2_ok_s3 <|
  b6sl_02_od2_ok_s4 <|
  b6sl_02_od2_ok_s5 <|
  b6sl_02_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
