/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB05bbCore

/-!
# Mixed Odd Chunk 2 for `[0.5165,0.517]x[1.381094,1.381875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9abb_05bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_05bb_od2_0 :
    m9abb_05bb_odBoxOk 2
      ⟨24, 25, 8, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_1 :
    m9abb_05bb_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_2 :
    m9abb_05bb_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_3 :
    m9abb_05bb_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_4 :
    m9abb_05bb_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_5 :
    m9abb_05bb_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_6 :
    m9abb_05bb_odBoxOk 2
      ⟨55, 56, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_7 :
    m9abb_05bb_odBoxOk 2
      ⟨112, 113, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_8 :
    m9abb_05bb_odBoxOk 2
      ⟨113, 114, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_9 :
    m9abb_05bb_odBoxOk 2
      ⟨114, 115, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_10 :
    m9abb_05bb_odBoxOk 2
      ⟨115, 116, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_11 :
    m9abb_05bb_odBoxOk 2
      ⟨116, 117, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_12 :
    m9abb_05bb_odBoxOk 2
      ⟨234, 235, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_13 :
    m9abb_05bb_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_14 :
    m9abb_05bb_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_15 :
    m9abb_05bb_odBoxOk 2
      ⟨237, 238, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_16 :
    m9abb_05bb_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_17 :
    m9abb_05bb_odBoxOk 2
      ⟨239, 240, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_18 :
    m9abb_05bb_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_19 :
    m9abb_05bb_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_20 :
    m9abb_05bb_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_21 :
    m9abb_05bb_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_22 :
    m9abb_05bb_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_23 :
    m9abb_05bb_odBoxOk 2
      ⟨245, 246, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_24 :
    m9abb_05bb_odBoxOk 2
      ⟨246, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_25 :
    m9abb_05bb_odBoxOk 2
      ⟨247, 248, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_26 :
    m9abb_05bb_odBoxOk 2
      ⟨496, 497, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_27 :
    m9abb_05bb_odBoxOk 2
      ⟨497, 498, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_28 :
    m9abb_05bb_odBoxOk 2
      ⟨498, 499, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_29 :
    m9abb_05bb_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_30 :
    m9abb_05bb_odBoxOk 2
      ⟨500, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_31 :
    m9abb_05bb_odBoxOk 2
      ⟨501, 502, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_32 :
    m9abb_05bb_odBoxOk 2
      ⟨502, 503, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_33 :
    m9abb_05bb_odBoxOk 2
      ⟨503, 504, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_34 :
    m9abb_05bb_odBoxOk 2
      ⟨504, 505, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_35 :
    m9abb_05bb_odBoxOk 2
      ⟨505, 506, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_36 :
    m9abb_05bb_odBoxOk 2
      ⟨506, 507, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_37 :
    m9abb_05bb_odBoxOk 2
      ⟨507, 508, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_38 :
    m9abb_05bb_odBoxOk 2
      ⟨508, 509, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_39 :
    m9abb_05bb_odBoxOk 2
      ⟨1018, 1019, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_40 :
    m9abb_05bb_odBoxOk 2
      ⟨1019, 1020, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_41 :
    m9abb_05bb_odBoxOk 2
      ⟨1020, 1021, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_42 :
    m9abb_05bb_odBoxOk 2
      ⟨1021, 1022, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_43 :
    m9abb_05bb_odBoxOk 2
      ⟨1022, 1023, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_44 :
    m9abb_05bb_odBoxOk 2
      ⟨1023, 1024, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_45 :
    m9abb_05bb_odBoxOk 2
      ⟨1024, 1025, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_46 :
    m9abb_05bb_odBoxOk 2
      ⟨1025, 1026, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_47 :
    m9abb_05bb_odBoxOk 2
      ⟨1026, 1027, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_48 :
    m9abb_05bb_odBoxOk 2
      ⟨1027, 1028, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_49 :
    m9abb_05bb_odBoxOk 2
      ⟨1028, 1029, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_50 :
    m9abb_05bb_odBoxOk 2
      ⟨1029, 1030, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_51 :
    m9abb_05bb_odBoxOk 2
      ⟨1030, 1031, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_52 :
    m9abb_05bb_odBoxOk 2
      ⟨1031, 1032, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_53 :
    m9abb_05bb_odBoxOk 2
      ⟨1032, 1033, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_54 :
    m9abb_05bb_odBoxOk 2
      ⟨1033, 1034, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_55 :
    m9abb_05bb_odBoxOk 2
      ⟨1034, 1035, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_56 :
    m9abb_05bb_odBoxOk 2
      ⟨1035, 1036, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_57 :
    m9abb_05bb_odBoxOk 2
      ⟨1036, 1037, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_58 :
    m9abb_05bb_odBoxOk 2
      ⟨1037, 1038, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_59 :
    m9abb_05bb_odBoxOk 2
      ⟨519, 520, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_60 :
    m9abb_05bb_odBoxOk 2
      ⟨520, 521, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_61 :
    m9abb_05bb_odBoxOk 2
      ⟨521, 522, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_62 :
    m9abb_05bb_odBoxOk 2
      ⟨522, 523, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_63 :
    m9abb_05bb_odBoxOk 2
      ⟨523, 524, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_64 :
    m9abb_05bb_odBoxOk 2
      ⟨524, 525, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_65 :
    m9abb_05bb_odBoxOk 2
      ⟨525, 526, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_66 :
    m9abb_05bb_odBoxOk 2
      ⟨526, 527, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_67 :
    m9abb_05bb_odBoxOk 2
      ⟨527, 528, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_68 :
    m9abb_05bb_odBoxOk 2
      ⟨528, 529, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_69 :
    m9abb_05bb_odBoxOk 2
      ⟨529, 530, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_70 :
    m9abb_05bb_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_71 :
    m9abb_05bb_odBoxOk 2
      ⟨531, 532, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_72 :
    m9abb_05bb_odBoxOk 2
      ⟨532, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_73 :
    m9abb_05bb_odBoxOk 2
      ⟨533, 534, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_74 :
    m9abb_05bb_odBoxOk 2
      ⟨534, 535, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_75 :
    m9abb_05bb_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_76 :
    m9abb_05bb_odBoxOk 2
      ⟨536, 537, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_77 :
    m9abb_05bb_odBoxOk 2
      ⟨537, 539, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_78 :
    m9abb_05bb_odBoxOk 2
      ⟨539, 541, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_79 :
    m9abb_05bb_odBoxOk 2
      ⟨541, 543, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_80 :
    m9abb_05bb_odBoxOk 2
      ⟨543, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_81 :
    m9abb_05bb_odBoxOk 2
      ⟨545, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_82 :
    m9abb_05bb_odBoxOk 2
      ⟨547, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_83 :
    m9abb_05bb_odBoxOk 2
      ⟨549, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_84 :
    m9abb_05bb_odBoxOk 2
      ⟨551, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_85 :
    m9abb_05bb_odBoxOk 2
      ⟨553, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_86 :
    m9abb_05bb_odBoxOk 2
      ⟨555, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_87 :
    m9abb_05bb_odBoxOk 2
      ⟨557, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_88 :
    m9abb_05bb_odBoxOk 2
      ⟨559, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_89 :
    m9abb_05bb_odBoxOk 2
      ⟨561, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_90 :
    m9abb_05bb_odBoxOk 2
      ⟨563, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_91 :
    m9abb_05bb_odBoxOk 2
      ⟨565, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_92 :
    m9abb_05bb_odBoxOk 2
      ⟨567, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_93 :
    m9abb_05bb_odBoxOk 2
      ⟨569, 571, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_94 :
    m9abb_05bb_odBoxOk 2
      ⟨571, 573, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_95 :
    m9abb_05bb_odBoxOk 2
      ⟨573, 575, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_96 :
    m9abb_05bb_odBoxOk 2
      ⟨575, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_97 :
    m9abb_05bb_odBoxOk 2
      ⟨577, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_98 :
    m9abb_05bb_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_99 :
    m9abb_05bb_odBoxOk 2
      ⟨581, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_100 :
    m9abb_05bb_odBoxOk 2
      ⟨583, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_101 :
    m9abb_05bb_odBoxOk 2
      ⟨585, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_102 :
    m9abb_05bb_odBoxOk 2
      ⟨587, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_103 :
    m9abb_05bb_odBoxOk 2
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_104 :
    m9abb_05bb_odBoxOk 2
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_105 :
    m9abb_05bb_odBoxOk 2
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_106 :
    m9abb_05bb_odBoxOk 2
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_107 :
    m9abb_05bb_odBoxOk 2
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_108 :
    m9abb_05bb_odBoxOk 2
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_109 :
    m9abb_05bb_odBoxOk 2
      ⟨601, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_110 :
    m9abb_05bb_odBoxOk 2
      ⟨603, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_111 :
    m9abb_05bb_odBoxOk 2
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_112 :
    m9abb_05bb_odBoxOk 2
      ⟨607, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_113 :
    m9abb_05bb_odBoxOk 2
      ⟨609, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_114 :
    m9abb_05bb_odBoxOk 2
      ⟨611, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_115 :
    m9abb_05bb_odBoxOk 2
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_116 :
    m9abb_05bb_odBoxOk 2
      ⟨615, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_117 :
    m9abb_05bb_odBoxOk 2
      ⟨617, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_118 :
    m9abb_05bb_odBoxOk 2
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_119 :
    m9abb_05bb_odBoxOk 2
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_120 :
    m9abb_05bb_odBoxOk 2
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_121 :
    m9abb_05bb_odBoxOk 2
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_122 :
    m9abb_05bb_odBoxOk 2
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_123 :
    m9abb_05bb_odBoxOk 2
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_124 :
    m9abb_05bb_odBoxOk 2
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_125 :
    m9abb_05bb_odBoxOk 2
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_126 :
    m9abb_05bb_odBoxOk 2
      ⟨635, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_127 :
    m9abb_05bb_odBoxOk 2
      ⟨637, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_128 :
    m9abb_05bb_odBoxOk 2
      ⟨639, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_129 :
    m9abb_05bb_odBoxOk 2
      ⟨641, 643, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_130 :
    m9abb_05bb_odBoxOk 2
      ⟨643, 645, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_131 :
    m9abb_05bb_odBoxOk 2
      ⟨645, 647, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_132 :
    m9abb_05bb_odBoxOk 2
      ⟨647, 649, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_133 :
    m9abb_05bb_odBoxOk 2
      ⟨649, 651, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_134 :
    m9abb_05bb_odBoxOk 2
      ⟨651, 653, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_135 :
    m9abb_05bb_odBoxOk 2
      ⟨653, 655, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_136 :
    m9abb_05bb_odBoxOk 2
      ⟨655, 657, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_137 :
    m9abb_05bb_odBoxOk 2
      ⟨657, 659, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_138 :
    m9abb_05bb_odBoxOk 2
      ⟨659, 661, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_139 :
    m9abb_05bb_odBoxOk 2
      ⟨661, 663, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_140 :
    m9abb_05bb_odBoxOk 2
      ⟨663, 665, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_141 :
    m9abb_05bb_odBoxOk 2
      ⟨665, 667, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_142 :
    m9abb_05bb_odBoxOk 2
      ⟨667, 669, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_143 :
    m9abb_05bb_odBoxOk 2
      ⟨669, 671, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_144 :
    m9abb_05bb_odBoxOk 2
      ⟨671, 673, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_145 :
    m9abb_05bb_odBoxOk 2
      ⟨673, 675, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_146 :
    m9abb_05bb_odBoxOk 2
      ⟨675, 677, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_147 :
    m9abb_05bb_odBoxOk 2
      ⟨677, 679, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_148 :
    m9abb_05bb_odBoxOk 2
      ⟨679, 681, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_149 :
    m9abb_05bb_odBoxOk 2
      ⟨681, 683, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_150 :
    m9abb_05bb_odBoxOk 2
      ⟨683, 685, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_151 :
    m9abb_05bb_odBoxOk 2
      ⟨685, 687, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_152 :
    m9abb_05bb_odBoxOk 2
      ⟨687, 689, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_153 :
    m9abb_05bb_odBoxOk 2
      ⟨689, 691, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_154 :
    m9abb_05bb_odBoxOk 2
      ⟨691, 693, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_155 :
    m9abb_05bb_odBoxOk 2
      ⟨693, 695, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_156 :
    m9abb_05bb_odBoxOk 2
      ⟨695, 697, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_157 :
    m9abb_05bb_odBoxOk 2
      ⟨697, 699, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_158 :
    m9abb_05bb_odBoxOk 2
      ⟨699, 701, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_159 :
    m9abb_05bb_odBoxOk 2
      ⟨701, 703, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_160 :
    m9abb_05bb_odBoxOk 2
      ⟨703, 705, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_161 :
    m9abb_05bb_odBoxOk 2
      ⟨705, 707, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_162 :
    m9abb_05bb_odBoxOk 2
      ⟨707, 709, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_163 :
    m9abb_05bb_odBoxOk 2
      ⟨709, 711, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_164 :
    m9abb_05bb_odBoxOk 2
      ⟨711, 713, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_165 :
    m9abb_05bb_odBoxOk 2
      ⟨713, 715, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_166 :
    m9abb_05bb_odBoxOk 2
      ⟨715, 717, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_167 :
    m9abb_05bb_odBoxOk 2
      ⟨717, 719, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_168 :
    m9abb_05bb_odBoxOk 2
      ⟨719, 721, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_169 :
    m9abb_05bb_odBoxOk 2
      ⟨721, 723, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_170 :
    m9abb_05bb_odBoxOk 2
      ⟨723, 725, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_171 :
    m9abb_05bb_odBoxOk 2
      ⟨725, 727, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_172 :
    m9abb_05bb_odBoxOk 2
      ⟨727, 729, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_173 :
    m9abb_05bb_odBoxOk 2
      ⟨729, 731, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_174 :
    m9abb_05bb_odBoxOk 2
      ⟨731, 733, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_175 :
    m9abb_05bb_odBoxOk 2
      ⟨733, 735, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_176 :
    m9abb_05bb_odBoxOk 2
      ⟨735, 737, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_177 :
    m9abb_05bb_odBoxOk 2
      ⟨737, 739, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_178 :
    m9abb_05bb_odBoxOk 2
      ⟨739, 741, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_179 :
    m9abb_05bb_odBoxOk 2
      ⟨741, 743, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_180 :
    m9abb_05bb_odBoxOk 2
      ⟨743, 745, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_181 :
    m9abb_05bb_odBoxOk 2
      ⟨745, 747, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_182 :
    m9abb_05bb_odBoxOk 2
      ⟨747, 749, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_183 :
    m9abb_05bb_odBoxOk 2
      ⟨749, 751, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_184 :
    m9abb_05bb_odBoxOk 2
      ⟨751, 753, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_185 :
    m9abb_05bb_odBoxOk 2
      ⟨753, 755, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_186 :
    m9abb_05bb_odBoxOk 2
      ⟨755, 757, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_187 :
    m9abb_05bb_odBoxOk 2
      ⟨757, 759, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_188 :
    m9abb_05bb_odBoxOk 2
      ⟨759, 761, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_189 :
    m9abb_05bb_odBoxOk 2
      ⟨761, 763, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_190 :
    m9abb_05bb_odBoxOk 2
      ⟨763, 765, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_191 :
    m9abb_05bb_odBoxOk 2
      ⟨765, 767, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_192 :
    m9abb_05bb_odBoxOk 2
      ⟨767, 769, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_193 :
    m9abb_05bb_odBoxOk 2
      ⟨769, 771, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_194 :
    m9abb_05bb_odBoxOk 2
      ⟨771, 773, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_195 :
    m9abb_05bb_odBoxOk 2
      ⟨773, 775, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_196 :
    m9abb_05bb_odBoxOk 2
      ⟨775, 777, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_197 :
    m9abb_05bb_odBoxOk 2
      ⟨777, 779, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_198 :
    m9abb_05bb_odBoxOk 2
      ⟨779, 781, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_199 :
    m9abb_05bb_odBoxOk 2
      ⟨781, 783, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_200 :
    m9abb_05bb_odBoxOk 2
      ⟨783, 785, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_201 :
    m9abb_05bb_odBoxOk 2
      ⟨785, 789, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_202 :
    m9abb_05bb_odBoxOk 2
      ⟨789, 793, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_203 :
    m9abb_05bb_odBoxOk 2
      ⟨793, 797, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_204 :
    m9abb_05bb_odBoxOk 2
      ⟨797, 801, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_205 :
    m9abb_05bb_odBoxOk 2
      ⟨801, 805, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_206 :
    m9abb_05bb_odBoxOk 2
      ⟨805, 809, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_207 :
    m9abb_05bb_odBoxOk 2
      ⟨809, 813, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_208 :
    m9abb_05bb_odBoxOk 2
      ⟨813, 817, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_209 :
    m9abb_05bb_odBoxOk 2
      ⟨817, 821, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_210 :
    m9abb_05bb_odBoxOk 2
      ⟨821, 825, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_211 :
    m9abb_05bb_odBoxOk 2
      ⟨825, 829, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_212 :
    m9abb_05bb_odBoxOk 2
      ⟨829, 833, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_213 :
    m9abb_05bb_odBoxOk 2
      ⟨833, 837, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_214 :
    m9abb_05bb_odBoxOk 2
      ⟨837, 841, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_215 :
    m9abb_05bb_odBoxOk 2
      ⟨841, 845, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_216 :
    m9abb_05bb_odBoxOk 2
      ⟨845, 849, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_217 :
    m9abb_05bb_odBoxOk 2
      ⟨849, 853, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_218 :
    m9abb_05bb_odBoxOk 2
      ⟨853, 857, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_219 :
    m9abb_05bb_odBoxOk 2
      ⟨857, 861, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_220 :
    m9abb_05bb_odBoxOk 2
      ⟨861, 865, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_221 :
    m9abb_05bb_odBoxOk 2
      ⟨865, 869, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_222 :
    m9abb_05bb_odBoxOk 2
      ⟨869, 873, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_223 :
    m9abb_05bb_odBoxOk 2
      ⟨873, 877, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_224 :
    m9abb_05bb_odBoxOk 2
      ⟨877, 881, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_225 :
    m9abb_05bb_odBoxOk 2
      ⟨881, 885, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_226 :
    m9abb_05bb_odBoxOk 2
      ⟨885, 889, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_227 :
    m9abb_05bb_odBoxOk 2
      ⟨889, 893, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_228 :
    m9abb_05bb_odBoxOk 2
      ⟨893, 897, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_229 :
    m9abb_05bb_odBoxOk 2
      ⟨897, 901, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_230 :
    m9abb_05bb_odBoxOk 2
      ⟨901, 905, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_231 :
    m9abb_05bb_odBoxOk 2
      ⟨905, 909, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_232 :
    m9abb_05bb_odBoxOk 2
      ⟨909, 913, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_233 :
    m9abb_05bb_odBoxOk 2
      ⟨913, 917, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_234 :
    m9abb_05bb_odBoxOk 2
      ⟨917, 921, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_235 :
    m9abb_05bb_odBoxOk 2
      ⟨921, 929, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_236 :
    m9abb_05bb_odBoxOk 2
      ⟨929, 937, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_237 :
    m9abb_05bb_odBoxOk 2
      ⟨937, 945, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_238 :
    m9abb_05bb_odBoxOk 2
      ⟨945, 953, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_239 :
    m9abb_05bb_odBoxOk 2
      ⟨953, 961, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_240 :
    m9abb_05bb_odBoxOk 2
      ⟨961, 969, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_241 :
    m9abb_05bb_odBoxOk 2
      ⟨969, 977, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_242 :
    m9abb_05bb_odBoxOk 2
      ⟨977, 985, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_243 :
    m9abb_05bb_odBoxOk 2
      ⟨985, 993, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_244 :
    m9abb_05bb_odBoxOk 2
      ⟨993, 1001, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_245 :
    m9abb_05bb_odBoxOk 2
      ⟨1001, 1009, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_246 :
    m9abb_05bb_odBoxOk 2
      ⟨1009, 1017, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_247 :
    m9abb_05bb_odBoxOk 2
      ⟨1017, 1025, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_248 :
    m9abb_05bb_odBoxOk 2
      ⟨1025, 1033, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_249 :
    m9abb_05bb_odBoxOk 2
      ⟨1033, 1041, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_250 :
    m9abb_05bb_odBoxOk 2
      ⟨1041, 1049, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_251 :
    m9abb_05bb_odBoxOk 2
      ⟨1049, 1057, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_252 :
    m9abb_05bb_odBoxOk 2
      ⟨1057, 1065, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_253 :
    m9abb_05bb_odBoxOk 2
      ⟨1065, 1073, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_254 :
    m9abb_05bb_odBoxOk 2
      ⟨1073, 1081, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_255 :
    m9abb_05bb_odBoxOk 2
      ⟨1081, 1097, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_256 :
    m9abb_05bb_odBoxOk 2
      ⟨1097, 1113, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_257 :
    m9abb_05bb_odBoxOk 2
      ⟨1113, 1129, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_258 :
    m9abb_05bb_odBoxOk 2
      ⟨1129, 1145, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_259 :
    m9abb_05bb_odBoxOk 2
      ⟨1145, 1161, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_260 :
    m9abb_05bb_odBoxOk 2
      ⟨1161, 1177, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_261 :
    m9abb_05bb_odBoxOk 2
      ⟨1177, 1193, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_262 :
    m9abb_05bb_odBoxOk 2
      ⟨1193, 1209, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_263 :
    m9abb_05bb_odBoxOk 2
      ⟨1209, 1225, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_264 :
    m9abb_05bb_odBoxOk 2
      ⟨1225, 1241, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_265 :
    m9abb_05bb_odBoxOk 2
      ⟨1241, 1257, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_266 :
    m9abb_05bb_odBoxOk 2
      ⟨1257, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_267 :
    m9abb_05bb_odBoxOk 2
      ⟨1273, 1289, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_268 :
    m9abb_05bb_odBoxOk 2
      ⟨1289, 1305, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_269 :
    m9abb_05bb_odBoxOk 2
      ⟨1305, 1321, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_270 :
    m9abb_05bb_odBoxOk 2
      ⟨1321, 1337, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_271 :
    m9abb_05bb_odBoxOk 2
      ⟨1337, 1353, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_272 :
    m9abb_05bb_odBoxOk 2
      ⟨1353, 1385, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_273 :
    m9abb_05bb_odBoxOk 2
      ⟨1385, 1417, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_274 :
    m9abb_05bb_odBoxOk 2
      ⟨1417, 1449, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_275 :
    m9abb_05bb_odBoxOk 2
      ⟨1449, 1481, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_276 :
    m9abb_05bb_odBoxOk 2
      ⟨1481, 1513, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_277 :
    m9abb_05bb_odBoxOk 2
      ⟨1513, 1545, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_278 :
    m9abb_05bb_odBoxOk 2
      ⟨1545, 1577, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_279 :
    m9abb_05bb_odBoxOk 2
      ⟨1577, 1609, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_280 :
    m9abb_05bb_odBoxOk 2
      ⟨1609, 1641, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_281 :
    m9abb_05bb_odBoxOk 2
      ⟨1641, 1673, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_282 :
    m9abb_05bb_odBoxOk 2
      ⟨1673, 1705, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_283 :
    m9abb_05bb_odBoxOk 2
      ⟨1705, 1737, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_284 :
    m9abb_05bb_odBoxOk 2
      ⟨1737, 1769, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_285 :
    m9abb_05bb_odBoxOk 2
      ⟨1769, 1801, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_286 :
    m9abb_05bb_odBoxOk 2
      ⟨1801, 1833, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_287 :
    m9abb_05bb_odBoxOk 2
      ⟨1833, 1865, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_288 :
    m9abb_05bb_odBoxOk 2
      ⟨1865, 1897, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_289 :
    m9abb_05bb_odBoxOk 2
      ⟨1897, 1961, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_290 :
    m9abb_05bb_odBoxOk 2
      ⟨1961, 2025, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_291 :
    m9abb_05bb_odBoxOk 2
      ⟨2025, 2089, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_292 :
    m9abb_05bb_odBoxOk 2
      ⟨2089, 2153, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_293 :
    m9abb_05bb_odBoxOk 2
      ⟨2153, 2217, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_294 :
    m9abb_05bb_odBoxOk 2
      ⟨2217, 2281, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_295 :
    m9abb_05bb_odBoxOk 2
      ⟨2281, 2345, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_296 :
    m9abb_05bb_odBoxOk 2
      ⟨2345, 2409, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_297 :
    m9abb_05bb_odBoxOk 2
      ⟨2409, 2473, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_298 :
    m9abb_05bb_odBoxOk 2
      ⟨2473, 2537, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_299 :
    m9abb_05bb_odBoxOk 2
      ⟨2537, 2601, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_300 :
    m9abb_05bb_odBoxOk 2
      ⟨2601, 2665, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_301 :
    m9abb_05bb_odBoxOk 2
      ⟨2665, 2729, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_302 :
    m9abb_05bb_odBoxOk 2
      ⟨2729, 2793, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_303 :
    m9abb_05bb_odBoxOk 2
      ⟨2793, 2857, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_304 :
    m9abb_05bb_odBoxOk 2
      ⟨2857, 2985, 128, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_305 :
    m9abb_05bb_odBoxOk 2
      ⟨2985, 3113, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_306 :
    m9abb_05bb_odBoxOk 2
      ⟨3113, 3241, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_307 :
    m9abb_05bb_odBoxOk 2
      ⟨3241, 3369, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_308 :
    m9abb_05bb_odBoxOk 2
      ⟨3369, 3497, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_309 :
    m9abb_05bb_odBoxOk 2
      ⟨3497, 3625, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_310 :
    m9abb_05bb_odBoxOk 2
      ⟨3625, 3753, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_311 :
    m9abb_05bb_odBoxOk 2
      ⟨3753, 3881, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_312 :
    m9abb_05bb_odBoxOk 2
      ⟨3881, 4009, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_313 :
    m9abb_05bb_odBoxOk 2
      ⟨4009, 4137, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_314 :
    m9abb_05bb_odBoxOk 2
      ⟨4137, 4265, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_315 :
    m9abb_05bb_odBoxOk 2
      ⟨4265, 4393, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_316 :
    m9abb_05bb_odBoxOk 2
      ⟨4393, 4521, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_317 :
    m9abb_05bb_odBoxOk 2
      ⟨4521, 4777, 128, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_318 :
    m9abb_05bb_odBoxOk 2
      ⟨4777, 5033, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_319 :
    m9abb_05bb_odBoxOk 2
      ⟨5033, 5289, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_320 :
    m9abb_05bb_odBoxOk 2
      ⟨5289, 5545, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_321 :
    m9abb_05bb_odBoxOk 2
      ⟨5545, 5801, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_322 :
    m9abb_05bb_odBoxOk 2
      ⟨5801, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2
      48 1
      520 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2
      48 1
      3 1 (m9abb_05bb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_59 <|
  hr
private theorem m9abb_05bb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2
      48 1
      623 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2
      48 1
      520 128 (m9abb_05bb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_119 <|
  hr
private theorem m9abb_05bb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2
      48 1
      743 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2
      48 1
      623 128 (m9abb_05bb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_179 <|
  hr
private theorem m9abb_05bb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2
      48 1
      961 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2
      48 1
      743 128 (m9abb_05bb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_239 <|
  hr
private theorem m9abb_05bb_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2
      48 1
      2601 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2
      48 1
      961 128 (m9abb_05bb_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_299 <|
  hr
private theorem m9abb_05bb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2
      48 1
      2601 128 m9abb_05bb_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od2_322 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_05bb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 2
      48 1
      3 1 m9abb_05bb_od2_boxes = true :=
  m9abb_05bb_od2_ok_s0 <|
  m9abb_05bb_od2_ok_s1 <|
  m9abb_05bb_od2_ok_s2 <|
  m9abb_05bb_od2_ok_s3 <|
  m9abb_05bb_od2_ok_s4 <|
  m9abb_05bb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
