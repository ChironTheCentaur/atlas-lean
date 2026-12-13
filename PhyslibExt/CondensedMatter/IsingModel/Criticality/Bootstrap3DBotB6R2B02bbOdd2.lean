/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B02bbCore

/-!
# Mixed Odd Chunk 2 for `[0.518225,0.5184]x[1.39775,1.398]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6r2b_02bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_02bb_od2_0 :
    b6r2b_02bb_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_1 :
    b6r2b_02bb_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_2 :
    b6r2b_02bb_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_3 :
    b6r2b_02bb_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_4 :
    b6r2b_02bb_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_5 :
    b6r2b_02bb_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_6 :
    b6r2b_02bb_odBoxOk 2
      ⟨55, 56, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_7 :
    b6r2b_02bb_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_8 :
    b6r2b_02bb_odBoxOk 2
      ⟨113, 114, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_9 :
    b6r2b_02bb_odBoxOk 2
      ⟨114, 115, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_10 :
    b6r2b_02bb_odBoxOk 2
      ⟨115, 116, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_11 :
    b6r2b_02bb_odBoxOk 2
      ⟨116, 117, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_12 :
    b6r2b_02bb_odBoxOk 2
      ⟨117, 118, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_13 :
    b6r2b_02bb_odBoxOk 2
      ⟨118, 119, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_14 :
    b6r2b_02bb_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_15 :
    b6r2b_02bb_odBoxOk 2
      ⟨239, 240, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_16 :
    b6r2b_02bb_odBoxOk 2
      ⟨240, 241, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_17 :
    b6r2b_02bb_odBoxOk 2
      ⟨241, 242, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_18 :
    b6r2b_02bb_odBoxOk 2
      ⟨242, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_19 :
    b6r2b_02bb_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_20 :
    b6r2b_02bb_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_21 :
    b6r2b_02bb_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_22 :
    b6r2b_02bb_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_23 :
    b6r2b_02bb_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_24 :
    b6r2b_02bb_odBoxOk 2
      ⟨248, 249, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_25 :
    b6r2b_02bb_odBoxOk 2
      ⟨249, 250, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_26 :
    b6r2b_02bb_odBoxOk 2
      ⟨250, 251, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_27 :
    b6r2b_02bb_odBoxOk 2
      ⟨502, 503, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_28 :
    b6r2b_02bb_odBoxOk 2
      ⟨503, 504, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_29 :
    b6r2b_02bb_odBoxOk 2
      ⟨504, 505, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_30 :
    b6r2b_02bb_odBoxOk 2
      ⟨505, 506, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_31 :
    b6r2b_02bb_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_32 :
    b6r2b_02bb_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_33 :
    b6r2b_02bb_odBoxOk 2
      ⟨508, 509, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_34 :
    b6r2b_02bb_odBoxOk 2
      ⟨509, 510, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_35 :
    b6r2b_02bb_odBoxOk 2
      ⟨510, 511, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_36 :
    b6r2b_02bb_odBoxOk 2
      ⟨511, 512, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_37 :
    b6r2b_02bb_odBoxOk 2
      ⟨512, 513, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_38 :
    b6r2b_02bb_odBoxOk 2
      ⟨513, 514, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_39 :
    b6r2b_02bb_odBoxOk 2
      ⟨514, 515, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_40 :
    b6r2b_02bb_odBoxOk 2
      ⟨1030, 1031, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_41 :
    b6r2b_02bb_odBoxOk 2
      ⟨1031, 1032, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_42 :
    b6r2b_02bb_odBoxOk 2
      ⟨1032, 1033, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_43 :
    b6r2b_02bb_odBoxOk 2
      ⟨1033, 1034, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_44 :
    b6r2b_02bb_odBoxOk 2
      ⟨1034, 1035, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_45 :
    b6r2b_02bb_odBoxOk 2
      ⟨1035, 1036, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_46 :
    b6r2b_02bb_odBoxOk 2
      ⟨1036, 1037, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_47 :
    b6r2b_02bb_odBoxOk 2
      ⟨1037, 1038, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_48 :
    b6r2b_02bb_odBoxOk 2
      ⟨1038, 1039, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_49 :
    b6r2b_02bb_odBoxOk 2
      ⟨1039, 1040, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_50 :
    b6r2b_02bb_odBoxOk 2
      ⟨1040, 1041, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_51 :
    b6r2b_02bb_odBoxOk 2
      ⟨1041, 1042, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_52 :
    b6r2b_02bb_odBoxOk 2
      ⟨521, 522, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_53 :
    b6r2b_02bb_odBoxOk 2
      ⟨522, 523, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_54 :
    b6r2b_02bb_odBoxOk 2
      ⟨523, 524, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_55 :
    b6r2b_02bb_odBoxOk 2
      ⟨524, 525, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_56 :
    b6r2b_02bb_odBoxOk 2
      ⟨525, 526, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_57 :
    b6r2b_02bb_odBoxOk 2
      ⟨526, 527, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_58 :
    b6r2b_02bb_odBoxOk 2
      ⟨527, 528, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_59 :
    b6r2b_02bb_odBoxOk 2
      ⟨528, 529, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_60 :
    b6r2b_02bb_odBoxOk 2
      ⟨529, 530, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_61 :
    b6r2b_02bb_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_62 :
    b6r2b_02bb_odBoxOk 2
      ⟨531, 532, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_63 :
    b6r2b_02bb_odBoxOk 2
      ⟨532, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_64 :
    b6r2b_02bb_odBoxOk 2
      ⟨533, 534, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_65 :
    b6r2b_02bb_odBoxOk 2
      ⟨534, 535, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_66 :
    b6r2b_02bb_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_67 :
    b6r2b_02bb_odBoxOk 2
      ⟨536, 537, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_68 :
    b6r2b_02bb_odBoxOk 2
      ⟨537, 538, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_69 :
    b6r2b_02bb_odBoxOk 2
      ⟨538, 539, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_70 :
    b6r2b_02bb_odBoxOk 2
      ⟨539, 541, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_71 :
    b6r2b_02bb_odBoxOk 2
      ⟨541, 543, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_72 :
    b6r2b_02bb_odBoxOk 2
      ⟨543, 545, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_73 :
    b6r2b_02bb_odBoxOk 2
      ⟨545, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_74 :
    b6r2b_02bb_odBoxOk 2
      ⟨547, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_75 :
    b6r2b_02bb_odBoxOk 2
      ⟨549, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_76 :
    b6r2b_02bb_odBoxOk 2
      ⟨551, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_77 :
    b6r2b_02bb_odBoxOk 2
      ⟨553, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_78 :
    b6r2b_02bb_odBoxOk 2
      ⟨555, 557, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_79 :
    b6r2b_02bb_odBoxOk 2
      ⟨557, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_80 :
    b6r2b_02bb_odBoxOk 2
      ⟨559, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_81 :
    b6r2b_02bb_odBoxOk 2
      ⟨561, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_82 :
    b6r2b_02bb_odBoxOk 2
      ⟨563, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_83 :
    b6r2b_02bb_odBoxOk 2
      ⟨565, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_84 :
    b6r2b_02bb_odBoxOk 2
      ⟨567, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_85 :
    b6r2b_02bb_odBoxOk 2
      ⟨569, 571, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_86 :
    b6r2b_02bb_odBoxOk 2
      ⟨571, 573, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_87 :
    b6r2b_02bb_odBoxOk 2
      ⟨573, 575, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_88 :
    b6r2b_02bb_odBoxOk 2
      ⟨575, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_89 :
    b6r2b_02bb_odBoxOk 2
      ⟨577, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_90 :
    b6r2b_02bb_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_91 :
    b6r2b_02bb_odBoxOk 2
      ⟨581, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_92 :
    b6r2b_02bb_odBoxOk 2
      ⟨583, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_93 :
    b6r2b_02bb_odBoxOk 2
      ⟨585, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_94 :
    b6r2b_02bb_odBoxOk 2
      ⟨587, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_95 :
    b6r2b_02bb_odBoxOk 2
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_96 :
    b6r2b_02bb_odBoxOk 2
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_97 :
    b6r2b_02bb_odBoxOk 2
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_98 :
    b6r2b_02bb_odBoxOk 2
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_99 :
    b6r2b_02bb_odBoxOk 2
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_100 :
    b6r2b_02bb_odBoxOk 2
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_101 :
    b6r2b_02bb_odBoxOk 2
      ⟨601, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_102 :
    b6r2b_02bb_odBoxOk 2
      ⟨603, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_103 :
    b6r2b_02bb_odBoxOk 2
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_104 :
    b6r2b_02bb_odBoxOk 2
      ⟨607, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_105 :
    b6r2b_02bb_odBoxOk 2
      ⟨609, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_106 :
    b6r2b_02bb_odBoxOk 2
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_107 :
    b6r2b_02bb_odBoxOk 2
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_108 :
    b6r2b_02bb_odBoxOk 2
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_109 :
    b6r2b_02bb_odBoxOk 2
      ⟨617, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_110 :
    b6r2b_02bb_odBoxOk 2
      ⟨619, 621, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_111 :
    b6r2b_02bb_odBoxOk 2
      ⟨621, 623, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_112 :
    b6r2b_02bb_odBoxOk 2
      ⟨623, 625, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_113 :
    b6r2b_02bb_odBoxOk 2
      ⟨625, 627, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_114 :
    b6r2b_02bb_odBoxOk 2
      ⟨627, 629, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_115 :
    b6r2b_02bb_odBoxOk 2
      ⟨629, 631, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_116 :
    b6r2b_02bb_odBoxOk 2
      ⟨631, 633, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_117 :
    b6r2b_02bb_odBoxOk 2
      ⟨633, 635, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_118 :
    b6r2b_02bb_odBoxOk 2
      ⟨635, 637, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_119 :
    b6r2b_02bb_odBoxOk 2
      ⟨637, 639, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_120 :
    b6r2b_02bb_odBoxOk 2
      ⟨639, 641, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_121 :
    b6r2b_02bb_odBoxOk 2
      ⟨641, 643, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_122 :
    b6r2b_02bb_odBoxOk 2
      ⟨643, 645, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_123 :
    b6r2b_02bb_odBoxOk 2
      ⟨645, 647, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_124 :
    b6r2b_02bb_odBoxOk 2
      ⟨647, 649, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_125 :
    b6r2b_02bb_odBoxOk 2
      ⟨649, 651, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_126 :
    b6r2b_02bb_odBoxOk 2
      ⟨651, 653, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_127 :
    b6r2b_02bb_odBoxOk 2
      ⟨653, 655, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_128 :
    b6r2b_02bb_odBoxOk 2
      ⟨655, 657, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_129 :
    b6r2b_02bb_odBoxOk 2
      ⟨657, 659, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_130 :
    b6r2b_02bb_odBoxOk 2
      ⟨659, 661, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_131 :
    b6r2b_02bb_odBoxOk 2
      ⟨661, 663, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_132 :
    b6r2b_02bb_odBoxOk 2
      ⟨663, 665, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_133 :
    b6r2b_02bb_odBoxOk 2
      ⟨665, 667, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_134 :
    b6r2b_02bb_odBoxOk 2
      ⟨667, 669, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_135 :
    b6r2b_02bb_odBoxOk 2
      ⟨669, 671, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_136 :
    b6r2b_02bb_odBoxOk 2
      ⟨671, 673, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_137 :
    b6r2b_02bb_odBoxOk 2
      ⟨673, 675, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_138 :
    b6r2b_02bb_odBoxOk 2
      ⟨675, 677, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_139 :
    b6r2b_02bb_odBoxOk 2
      ⟨677, 679, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_140 :
    b6r2b_02bb_odBoxOk 2
      ⟨679, 681, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_141 :
    b6r2b_02bb_odBoxOk 2
      ⟨681, 683, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_142 :
    b6r2b_02bb_odBoxOk 2
      ⟨683, 685, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_143 :
    b6r2b_02bb_odBoxOk 2
      ⟨685, 687, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_144 :
    b6r2b_02bb_odBoxOk 2
      ⟨687, 689, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_145 :
    b6r2b_02bb_odBoxOk 2
      ⟨689, 691, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_146 :
    b6r2b_02bb_odBoxOk 2
      ⟨691, 693, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_147 :
    b6r2b_02bb_odBoxOk 2
      ⟨693, 695, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_148 :
    b6r2b_02bb_odBoxOk 2
      ⟨695, 697, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_149 :
    b6r2b_02bb_odBoxOk 2
      ⟨697, 699, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_150 :
    b6r2b_02bb_odBoxOk 2
      ⟨699, 701, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_151 :
    b6r2b_02bb_odBoxOk 2
      ⟨701, 703, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_152 :
    b6r2b_02bb_odBoxOk 2
      ⟨703, 705, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_153 :
    b6r2b_02bb_odBoxOk 2
      ⟨705, 707, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_154 :
    b6r2b_02bb_odBoxOk 2
      ⟨707, 709, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_155 :
    b6r2b_02bb_odBoxOk 2
      ⟨709, 711, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_156 :
    b6r2b_02bb_odBoxOk 2
      ⟨711, 713, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_157 :
    b6r2b_02bb_odBoxOk 2
      ⟨713, 715, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_158 :
    b6r2b_02bb_odBoxOk 2
      ⟨715, 717, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_159 :
    b6r2b_02bb_odBoxOk 2
      ⟨717, 719, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_160 :
    b6r2b_02bb_odBoxOk 2
      ⟨719, 721, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_161 :
    b6r2b_02bb_odBoxOk 2
      ⟨721, 723, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_162 :
    b6r2b_02bb_odBoxOk 2
      ⟨723, 725, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_163 :
    b6r2b_02bb_odBoxOk 2
      ⟨725, 727, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_164 :
    b6r2b_02bb_odBoxOk 2
      ⟨727, 729, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_165 :
    b6r2b_02bb_odBoxOk 2
      ⟨729, 731, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_166 :
    b6r2b_02bb_odBoxOk 2
      ⟨731, 733, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_167 :
    b6r2b_02bb_odBoxOk 2
      ⟨733, 735, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_168 :
    b6r2b_02bb_odBoxOk 2
      ⟨735, 739, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_169 :
    b6r2b_02bb_odBoxOk 2
      ⟨739, 743, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_170 :
    b6r2b_02bb_odBoxOk 2
      ⟨743, 747, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_171 :
    b6r2b_02bb_odBoxOk 2
      ⟨747, 751, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_172 :
    b6r2b_02bb_odBoxOk 2
      ⟨751, 755, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_173 :
    b6r2b_02bb_odBoxOk 2
      ⟨755, 759, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_174 :
    b6r2b_02bb_odBoxOk 2
      ⟨759, 763, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_175 :
    b6r2b_02bb_odBoxOk 2
      ⟨763, 767, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_176 :
    b6r2b_02bb_odBoxOk 2
      ⟨767, 771, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_177 :
    b6r2b_02bb_odBoxOk 2
      ⟨771, 775, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_178 :
    b6r2b_02bb_odBoxOk 2
      ⟨775, 779, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_179 :
    b6r2b_02bb_odBoxOk 2
      ⟨779, 783, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_180 :
    b6r2b_02bb_odBoxOk 2
      ⟨783, 787, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_181 :
    b6r2b_02bb_odBoxOk 2
      ⟨787, 791, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_182 :
    b6r2b_02bb_odBoxOk 2
      ⟨791, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_183 :
    b6r2b_02bb_odBoxOk 2
      ⟨795, 799, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_184 :
    b6r2b_02bb_odBoxOk 2
      ⟨799, 803, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_185 :
    b6r2b_02bb_odBoxOk 2
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_186 :
    b6r2b_02bb_odBoxOk 2
      ⟨807, 811, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_187 :
    b6r2b_02bb_odBoxOk 2
      ⟨811, 815, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_188 :
    b6r2b_02bb_odBoxOk 2
      ⟨815, 819, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_189 :
    b6r2b_02bb_odBoxOk 2
      ⟨819, 823, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_190 :
    b6r2b_02bb_odBoxOk 2
      ⟨823, 827, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_191 :
    b6r2b_02bb_odBoxOk 2
      ⟨827, 831, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_192 :
    b6r2b_02bb_odBoxOk 2
      ⟨831, 835, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_193 :
    b6r2b_02bb_odBoxOk 2
      ⟨835, 839, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_194 :
    b6r2b_02bb_odBoxOk 2
      ⟨839, 843, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_195 :
    b6r2b_02bb_odBoxOk 2
      ⟨843, 847, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_196 :
    b6r2b_02bb_odBoxOk 2
      ⟨847, 851, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_197 :
    b6r2b_02bb_odBoxOk 2
      ⟨851, 855, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_198 :
    b6r2b_02bb_odBoxOk 2
      ⟨855, 859, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_199 :
    b6r2b_02bb_odBoxOk 2
      ⟨859, 863, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_200 :
    b6r2b_02bb_odBoxOk 2
      ⟨863, 867, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_201 :
    b6r2b_02bb_odBoxOk 2
      ⟨867, 871, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_202 :
    b6r2b_02bb_odBoxOk 2
      ⟨871, 875, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_203 :
    b6r2b_02bb_odBoxOk 2
      ⟨875, 879, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_204 :
    b6r2b_02bb_odBoxOk 2
      ⟨879, 883, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_205 :
    b6r2b_02bb_odBoxOk 2
      ⟨883, 887, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_206 :
    b6r2b_02bb_odBoxOk 2
      ⟨887, 891, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_207 :
    b6r2b_02bb_odBoxOk 2
      ⟨891, 895, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_208 :
    b6r2b_02bb_odBoxOk 2
      ⟨895, 899, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_209 :
    b6r2b_02bb_odBoxOk 2
      ⟨899, 903, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_210 :
    b6r2b_02bb_odBoxOk 2
      ⟨903, 911, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_211 :
    b6r2b_02bb_odBoxOk 2
      ⟨911, 919, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_212 :
    b6r2b_02bb_odBoxOk 2
      ⟨919, 927, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_213 :
    b6r2b_02bb_odBoxOk 2
      ⟨927, 935, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_214 :
    b6r2b_02bb_odBoxOk 2
      ⟨935, 943, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_215 :
    b6r2b_02bb_odBoxOk 2
      ⟨943, 951, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_216 :
    b6r2b_02bb_odBoxOk 2
      ⟨951, 959, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_217 :
    b6r2b_02bb_odBoxOk 2
      ⟨959, 967, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_218 :
    b6r2b_02bb_odBoxOk 2
      ⟨967, 975, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_219 :
    b6r2b_02bb_odBoxOk 2
      ⟨975, 983, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_220 :
    b6r2b_02bb_odBoxOk 2
      ⟨983, 991, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_221 :
    b6r2b_02bb_odBoxOk 2
      ⟨991, 999, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_222 :
    b6r2b_02bb_odBoxOk 2
      ⟨999, 1007, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_223 :
    b6r2b_02bb_odBoxOk 2
      ⟨1007, 1015, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_224 :
    b6r2b_02bb_odBoxOk 2
      ⟨1015, 1023, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_225 :
    b6r2b_02bb_odBoxOk 2
      ⟨1023, 1031, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_226 :
    b6r2b_02bb_odBoxOk 2
      ⟨1031, 1039, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_227 :
    b6r2b_02bb_odBoxOk 2
      ⟨1039, 1047, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_228 :
    b6r2b_02bb_odBoxOk 2
      ⟨1047, 1055, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_229 :
    b6r2b_02bb_odBoxOk 2
      ⟨1055, 1071, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_230 :
    b6r2b_02bb_odBoxOk 2
      ⟨1071, 1087, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_231 :
    b6r2b_02bb_odBoxOk 2
      ⟨1087, 1103, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_232 :
    b6r2b_02bb_odBoxOk 2
      ⟨1103, 1119, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_233 :
    b6r2b_02bb_odBoxOk 2
      ⟨1119, 1135, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_234 :
    b6r2b_02bb_odBoxOk 2
      ⟨1135, 1151, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_235 :
    b6r2b_02bb_odBoxOk 2
      ⟨1151, 1167, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_236 :
    b6r2b_02bb_odBoxOk 2
      ⟨1167, 1183, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_237 :
    b6r2b_02bb_odBoxOk 2
      ⟨1183, 1199, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_238 :
    b6r2b_02bb_odBoxOk 2
      ⟨1199, 1215, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_239 :
    b6r2b_02bb_odBoxOk 2
      ⟨1215, 1231, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_240 :
    b6r2b_02bb_odBoxOk 2
      ⟨1231, 1247, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_241 :
    b6r2b_02bb_odBoxOk 2
      ⟨1247, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_242 :
    b6r2b_02bb_odBoxOk 2
      ⟨1263, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_243 :
    b6r2b_02bb_odBoxOk 2
      ⟨1279, 1295, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_244 :
    b6r2b_02bb_odBoxOk 2
      ⟨1295, 1327, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_245 :
    b6r2b_02bb_odBoxOk 2
      ⟨1327, 1359, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_246 :
    b6r2b_02bb_odBoxOk 2
      ⟨1359, 1391, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_247 :
    b6r2b_02bb_odBoxOk 2
      ⟨1391, 1423, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_248 :
    b6r2b_02bb_odBoxOk 2
      ⟨1423, 1455, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_249 :
    b6r2b_02bb_odBoxOk 2
      ⟨1455, 1487, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_250 :
    b6r2b_02bb_odBoxOk 2
      ⟨1487, 1519, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_251 :
    b6r2b_02bb_odBoxOk 2
      ⟨1519, 1551, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_252 :
    b6r2b_02bb_odBoxOk 2
      ⟨1551, 1583, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_253 :
    b6r2b_02bb_odBoxOk 2
      ⟨1583, 1615, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_254 :
    b6r2b_02bb_odBoxOk 2
      ⟨1615, 1647, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_255 :
    b6r2b_02bb_odBoxOk 2
      ⟨1647, 1679, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_256 :
    b6r2b_02bb_odBoxOk 2
      ⟨1679, 1743, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_257 :
    b6r2b_02bb_odBoxOk 2
      ⟨1743, 1807, 128, 35, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_258 :
    b6r2b_02bb_odBoxOk 2
      ⟨1807, 1871, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_259 :
    b6r2b_02bb_odBoxOk 2
      ⟨1871, 1935, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_260 :
    b6r2b_02bb_odBoxOk 2
      ⟨1935, 1999, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_261 :
    b6r2b_02bb_odBoxOk 2
      ⟨1999, 2063, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_262 :
    b6r2b_02bb_odBoxOk 2
      ⟨2063, 2127, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_263 :
    b6r2b_02bb_odBoxOk 2
      ⟨2127, 2191, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_264 :
    b6r2b_02bb_odBoxOk 2
      ⟨2191, 2255, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_265 :
    b6r2b_02bb_odBoxOk 2
      ⟨2255, 2319, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_266 :
    b6r2b_02bb_odBoxOk 2
      ⟨2319, 2383, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_267 :
    b6r2b_02bb_odBoxOk 2
      ⟨2383, 2511, 128, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_268 :
    b6r2b_02bb_odBoxOk 2
      ⟨2511, 2639, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_269 :
    b6r2b_02bb_odBoxOk 2
      ⟨2639, 2767, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_270 :
    b6r2b_02bb_odBoxOk 2
      ⟨2767, 2895, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_271 :
    b6r2b_02bb_odBoxOk 2
      ⟨2895, 3023, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_272 :
    b6r2b_02bb_odBoxOk 2
      ⟨3023, 3151, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_273 :
    b6r2b_02bb_odBoxOk 2
      ⟨3151, 3279, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_274 :
    b6r2b_02bb_odBoxOk 2
      ⟨3279, 3407, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_275 :
    b6r2b_02bb_odBoxOk 2
      ⟨3407, 3535, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_276 :
    b6r2b_02bb_odBoxOk 2
      ⟨3535, 3663, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_277 :
    b6r2b_02bb_odBoxOk 2
      ⟨3663, 3791, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_278 :
    b6r2b_02bb_odBoxOk 2
      ⟨3791, 4047, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_279 :
    b6r2b_02bb_odBoxOk 2
      ⟨4047, 4303, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_280 :
    b6r2b_02bb_odBoxOk 2
      ⟨4303, 4559, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_281 :
    b6r2b_02bb_odBoxOk 2
      ⟨4559, 4815, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_282 :
    b6r2b_02bb_odBoxOk 2
      ⟨4815, 5071, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_283 :
    b6r2b_02bb_odBoxOk 2
      ⟨5071, 5327, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_284 :
    b6r2b_02bb_odBoxOk 2
      ⟨5327, 5583, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_285 :
    b6r2b_02bb_odBoxOk 2
      ⟨5583, 5839, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_286 :
    b6r2b_02bb_odBoxOk 2
      ⟨5839, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_02bb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 2
      48 1
      529 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 2
      48 1
      3 1 (b6r2b_02bb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_59 <|
  hr
private theorem b6r2b_02bb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 2
      48 1
      639 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 2
      48 1
      529 128 (b6r2b_02bb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_119 <|
  hr
private theorem b6r2b_02bb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 2
      48 1
      783 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 2
      48 1
      639 128 (b6r2b_02bb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_179 <|
  hr
private theorem b6r2b_02bb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 2
      48 1
      1231 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 2
      48 1
      783 128 (b6r2b_02bb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_239 <|
  hr
private theorem b6r2b_02bb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 2
      48 1
      1231 128 b6r2b_02bb_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_02bb_od2_286 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2b_02bb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_02bb_pPos b6r2b_02bb_pNeg b6r2b_02bb_pPosCol b6r2b_02bb_pNegCol
      20729 20736 55910 55920 40000 2
      48 1
      3 1 b6r2b_02bb_od2_boxes = true :=
  b6r2b_02bb_od2_ok_s0 <|
  b6r2b_02bb_od2_ok_s1 <|
  b6r2b_02bb_od2_ok_s2 <|
  b6r2b_02bb_od2_ok_s3 <|
  b6r2b_02bb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
