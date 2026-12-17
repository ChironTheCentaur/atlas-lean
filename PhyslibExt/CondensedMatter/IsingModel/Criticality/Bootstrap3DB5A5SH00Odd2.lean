/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5A5SH00Core

/-!
# Mixed Odd Chunk 2 for `[0.517,0.51735]x[1.382083,1.382792]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b5a5sh_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5a5sh_00_od2_0 :
    b5a5sh_00_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_1 :
    b5a5sh_00_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_2 :
    b5a5sh_00_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_3 :
    b5a5sh_00_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_4 :
    b5a5sh_00_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_5 :
    b5a5sh_00_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_6 :
    b5a5sh_00_odBoxOk 2
      ⟨55, 56, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_7 :
    b5a5sh_00_odBoxOk 2
      ⟨112, 113, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_8 :
    b5a5sh_00_odBoxOk 2
      ⟨113, 114, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_9 :
    b5a5sh_00_odBoxOk 2
      ⟨114, 115, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_10 :
    b5a5sh_00_odBoxOk 2
      ⟨115, 116, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_11 :
    b5a5sh_00_odBoxOk 2
      ⟨232, 233, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_12 :
    b5a5sh_00_odBoxOk 2
      ⟨233, 234, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_13 :
    b5a5sh_00_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_14 :
    b5a5sh_00_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_15 :
    b5a5sh_00_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_16 :
    b5a5sh_00_odBoxOk 2
      ⟨237, 238, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_17 :
    b5a5sh_00_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_18 :
    b5a5sh_00_odBoxOk 2
      ⟨239, 240, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_19 :
    b5a5sh_00_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_20 :
    b5a5sh_00_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_21 :
    b5a5sh_00_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_22 :
    b5a5sh_00_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_23 :
    b5a5sh_00_odBoxOk 2
      ⟨244, 245, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_24 :
    b5a5sh_00_odBoxOk 2
      ⟨245, 246, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_25 :
    b5a5sh_00_odBoxOk 2
      ⟨246, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_26 :
    b5a5sh_00_odBoxOk 2
      ⟨247, 248, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_27 :
    b5a5sh_00_odBoxOk 2
      ⟨496, 497, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_28 :
    b5a5sh_00_odBoxOk 2
      ⟨497, 498, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_29 :
    b5a5sh_00_odBoxOk 2
      ⟨498, 499, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_30 :
    b5a5sh_00_odBoxOk 2
      ⟨499, 500, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_31 :
    b5a5sh_00_odBoxOk 2
      ⟨500, 501, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_32 :
    b5a5sh_00_odBoxOk 2
      ⟨501, 502, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_33 :
    b5a5sh_00_odBoxOk 2
      ⟨502, 503, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_34 :
    b5a5sh_00_odBoxOk 2
      ⟨503, 504, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_35 :
    b5a5sh_00_odBoxOk 2
      ⟨504, 505, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_36 :
    b5a5sh_00_odBoxOk 2
      ⟨505, 506, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_37 :
    b5a5sh_00_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_38 :
    b5a5sh_00_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_39 :
    b5a5sh_00_odBoxOk 2
      ⟨508, 509, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_40 :
    b5a5sh_00_odBoxOk 2
      ⟨509, 510, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_41 :
    b5a5sh_00_odBoxOk 2
      ⟨510, 511, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_42 :
    b5a5sh_00_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_43 :
    b5a5sh_00_odBoxOk 2
      ⟨512, 513, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_44 :
    b5a5sh_00_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_45 :
    b5a5sh_00_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_46 :
    b5a5sh_00_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_47 :
    b5a5sh_00_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_48 :
    b5a5sh_00_odBoxOk 2
      ⟨517, 518, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_49 :
    b5a5sh_00_odBoxOk 2
      ⟨518, 519, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_50 :
    b5a5sh_00_odBoxOk 2
      ⟨519, 520, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_51 :
    b5a5sh_00_odBoxOk 2
      ⟨520, 521, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_52 :
    b5a5sh_00_odBoxOk 2
      ⟨521, 522, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_53 :
    b5a5sh_00_odBoxOk 2
      ⟨522, 523, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_54 :
    b5a5sh_00_odBoxOk 2
      ⟨523, 524, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_55 :
    b5a5sh_00_odBoxOk 2
      ⟨524, 525, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_56 :
    b5a5sh_00_odBoxOk 2
      ⟨525, 527, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_57 :
    b5a5sh_00_odBoxOk 2
      ⟨527, 529, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_58 :
    b5a5sh_00_odBoxOk 2
      ⟨529, 531, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_59 :
    b5a5sh_00_odBoxOk 2
      ⟨531, 533, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_60 :
    b5a5sh_00_odBoxOk 2
      ⟨533, 535, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_61 :
    b5a5sh_00_odBoxOk 2
      ⟨535, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_62 :
    b5a5sh_00_odBoxOk 2
      ⟨537, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_63 :
    b5a5sh_00_odBoxOk 2
      ⟨539, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_64 :
    b5a5sh_00_odBoxOk 2
      ⟨541, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_65 :
    b5a5sh_00_odBoxOk 2
      ⟨543, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_66 :
    b5a5sh_00_odBoxOk 2
      ⟨545, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_67 :
    b5a5sh_00_odBoxOk 2
      ⟨547, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_68 :
    b5a5sh_00_odBoxOk 2
      ⟨549, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_69 :
    b5a5sh_00_odBoxOk 2
      ⟨551, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_70 :
    b5a5sh_00_odBoxOk 2
      ⟨553, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_71 :
    b5a5sh_00_odBoxOk 2
      ⟨555, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_72 :
    b5a5sh_00_odBoxOk 2
      ⟨557, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_73 :
    b5a5sh_00_odBoxOk 2
      ⟨559, 561, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_74 :
    b5a5sh_00_odBoxOk 2
      ⟨561, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_75 :
    b5a5sh_00_odBoxOk 2
      ⟨563, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_76 :
    b5a5sh_00_odBoxOk 2
      ⟨565, 567, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_77 :
    b5a5sh_00_odBoxOk 2
      ⟨567, 569, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_78 :
    b5a5sh_00_odBoxOk 2
      ⟨569, 571, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_79 :
    b5a5sh_00_odBoxOk 2
      ⟨571, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_80 :
    b5a5sh_00_odBoxOk 2
      ⟨573, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_81 :
    b5a5sh_00_odBoxOk 2
      ⟨575, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_82 :
    b5a5sh_00_odBoxOk 2
      ⟨577, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_83 :
    b5a5sh_00_odBoxOk 2
      ⟨579, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_84 :
    b5a5sh_00_odBoxOk 2
      ⟨581, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_85 :
    b5a5sh_00_odBoxOk 2
      ⟨583, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_86 :
    b5a5sh_00_odBoxOk 2
      ⟨585, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_87 :
    b5a5sh_00_odBoxOk 2
      ⟨587, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_88 :
    b5a5sh_00_odBoxOk 2
      ⟨589, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_89 :
    b5a5sh_00_odBoxOk 2
      ⟨591, 593, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_90 :
    b5a5sh_00_odBoxOk 2
      ⟨593, 595, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_91 :
    b5a5sh_00_odBoxOk 2
      ⟨595, 597, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_92 :
    b5a5sh_00_odBoxOk 2
      ⟨597, 599, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_93 :
    b5a5sh_00_odBoxOk 2
      ⟨599, 601, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_94 :
    b5a5sh_00_odBoxOk 2
      ⟨601, 603, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_95 :
    b5a5sh_00_odBoxOk 2
      ⟨603, 605, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_96 :
    b5a5sh_00_odBoxOk 2
      ⟨605, 607, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_97 :
    b5a5sh_00_odBoxOk 2
      ⟨607, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_98 :
    b5a5sh_00_odBoxOk 2
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_99 :
    b5a5sh_00_odBoxOk 2
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_100 :
    b5a5sh_00_odBoxOk 2
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_101 :
    b5a5sh_00_odBoxOk 2
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_102 :
    b5a5sh_00_odBoxOk 2
      ⟨617, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_103 :
    b5a5sh_00_odBoxOk 2
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_104 :
    b5a5sh_00_odBoxOk 2
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_105 :
    b5a5sh_00_odBoxOk 2
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_106 :
    b5a5sh_00_odBoxOk 2
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_107 :
    b5a5sh_00_odBoxOk 2
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_108 :
    b5a5sh_00_odBoxOk 2
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_109 :
    b5a5sh_00_odBoxOk 2
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_110 :
    b5a5sh_00_odBoxOk 2
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_111 :
    b5a5sh_00_odBoxOk 2
      ⟨635, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_112 :
    b5a5sh_00_odBoxOk 2
      ⟨637, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_113 :
    b5a5sh_00_odBoxOk 2
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_114 :
    b5a5sh_00_odBoxOk 2
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_115 :
    b5a5sh_00_odBoxOk 2
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_116 :
    b5a5sh_00_odBoxOk 2
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_117 :
    b5a5sh_00_odBoxOk 2
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_118 :
    b5a5sh_00_odBoxOk 2
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_119 :
    b5a5sh_00_odBoxOk 2
      ⟨651, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_120 :
    b5a5sh_00_odBoxOk 2
      ⟨653, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_121 :
    b5a5sh_00_odBoxOk 2
      ⟨655, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_122 :
    b5a5sh_00_odBoxOk 2
      ⟨657, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_123 :
    b5a5sh_00_odBoxOk 2
      ⟨659, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_124 :
    b5a5sh_00_odBoxOk 2
      ⟨661, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_125 :
    b5a5sh_00_odBoxOk 2
      ⟨663, 665, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_126 :
    b5a5sh_00_odBoxOk 2
      ⟨665, 667, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_127 :
    b5a5sh_00_odBoxOk 2
      ⟨667, 669, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_128 :
    b5a5sh_00_odBoxOk 2
      ⟨669, 671, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_129 :
    b5a5sh_00_odBoxOk 2
      ⟨671, 673, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_130 :
    b5a5sh_00_odBoxOk 2
      ⟨673, 675, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_131 :
    b5a5sh_00_odBoxOk 2
      ⟨675, 677, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_132 :
    b5a5sh_00_odBoxOk 2
      ⟨677, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_133 :
    b5a5sh_00_odBoxOk 2
      ⟨679, 681, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_134 :
    b5a5sh_00_odBoxOk 2
      ⟨681, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_135 :
    b5a5sh_00_odBoxOk 2
      ⟨683, 685, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_136 :
    b5a5sh_00_odBoxOk 2
      ⟨685, 689, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_137 :
    b5a5sh_00_odBoxOk 2
      ⟨689, 693, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_138 :
    b5a5sh_00_odBoxOk 2
      ⟨693, 697, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_139 :
    b5a5sh_00_odBoxOk 2
      ⟨697, 701, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_140 :
    b5a5sh_00_odBoxOk 2
      ⟨701, 705, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_141 :
    b5a5sh_00_odBoxOk 2
      ⟨705, 709, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_142 :
    b5a5sh_00_odBoxOk 2
      ⟨709, 713, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_143 :
    b5a5sh_00_odBoxOk 2
      ⟨713, 717, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_144 :
    b5a5sh_00_odBoxOk 2
      ⟨717, 721, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_145 :
    b5a5sh_00_odBoxOk 2
      ⟨721, 725, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_146 :
    b5a5sh_00_odBoxOk 2
      ⟨725, 729, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_147 :
    b5a5sh_00_odBoxOk 2
      ⟨729, 733, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_148 :
    b5a5sh_00_odBoxOk 2
      ⟨733, 737, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_149 :
    b5a5sh_00_odBoxOk 2
      ⟨737, 741, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_150 :
    b5a5sh_00_odBoxOk 2
      ⟨741, 745, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_151 :
    b5a5sh_00_odBoxOk 2
      ⟨745, 749, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_152 :
    b5a5sh_00_odBoxOk 2
      ⟨749, 753, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_153 :
    b5a5sh_00_odBoxOk 2
      ⟨753, 757, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_154 :
    b5a5sh_00_odBoxOk 2
      ⟨757, 761, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_155 :
    b5a5sh_00_odBoxOk 2
      ⟨761, 765, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_156 :
    b5a5sh_00_odBoxOk 2
      ⟨765, 769, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_157 :
    b5a5sh_00_odBoxOk 2
      ⟨769, 773, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_158 :
    b5a5sh_00_odBoxOk 2
      ⟨773, 777, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_159 :
    b5a5sh_00_odBoxOk 2
      ⟨777, 781, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_160 :
    b5a5sh_00_odBoxOk 2
      ⟨781, 785, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_161 :
    b5a5sh_00_odBoxOk 2
      ⟨785, 789, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_162 :
    b5a5sh_00_odBoxOk 2
      ⟨789, 793, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_163 :
    b5a5sh_00_odBoxOk 2
      ⟨793, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_164 :
    b5a5sh_00_odBoxOk 2
      ⟨797, 801, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_165 :
    b5a5sh_00_odBoxOk 2
      ⟨801, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_166 :
    b5a5sh_00_odBoxOk 2
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_167 :
    b5a5sh_00_odBoxOk 2
      ⟨809, 813, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_168 :
    b5a5sh_00_odBoxOk 2
      ⟨813, 817, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_169 :
    b5a5sh_00_odBoxOk 2
      ⟨817, 821, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_170 :
    b5a5sh_00_odBoxOk 2
      ⟨821, 825, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_171 :
    b5a5sh_00_odBoxOk 2
      ⟨825, 829, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_172 :
    b5a5sh_00_odBoxOk 2
      ⟨829, 833, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_173 :
    b5a5sh_00_odBoxOk 2
      ⟨833, 837, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_174 :
    b5a5sh_00_odBoxOk 2
      ⟨837, 841, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_175 :
    b5a5sh_00_odBoxOk 2
      ⟨841, 845, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_176 :
    b5a5sh_00_odBoxOk 2
      ⟨845, 849, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_177 :
    b5a5sh_00_odBoxOk 2
      ⟨849, 853, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_178 :
    b5a5sh_00_odBoxOk 2
      ⟨853, 857, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_179 :
    b5a5sh_00_odBoxOk 2
      ⟨857, 861, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_180 :
    b5a5sh_00_odBoxOk 2
      ⟨861, 865, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_181 :
    b5a5sh_00_odBoxOk 2
      ⟨865, 869, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_182 :
    b5a5sh_00_odBoxOk 2
      ⟨869, 873, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_183 :
    b5a5sh_00_odBoxOk 2
      ⟨873, 877, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_184 :
    b5a5sh_00_odBoxOk 2
      ⟨877, 881, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_185 :
    b5a5sh_00_odBoxOk 2
      ⟨881, 885, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_186 :
    b5a5sh_00_odBoxOk 2
      ⟨885, 889, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_187 :
    b5a5sh_00_odBoxOk 2
      ⟨889, 893, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_188 :
    b5a5sh_00_odBoxOk 2
      ⟨893, 897, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_189 :
    b5a5sh_00_odBoxOk 2
      ⟨897, 901, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_190 :
    b5a5sh_00_odBoxOk 2
      ⟨901, 905, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_191 :
    b5a5sh_00_odBoxOk 2
      ⟨905, 909, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_192 :
    b5a5sh_00_odBoxOk 2
      ⟨909, 913, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_193 :
    b5a5sh_00_odBoxOk 2
      ⟨913, 917, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_194 :
    b5a5sh_00_odBoxOk 2
      ⟨917, 921, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_195 :
    b5a5sh_00_odBoxOk 2
      ⟨921, 925, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_196 :
    b5a5sh_00_odBoxOk 2
      ⟨925, 929, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_197 :
    b5a5sh_00_odBoxOk 2
      ⟨929, 933, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_198 :
    b5a5sh_00_odBoxOk 2
      ⟨933, 937, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_199 :
    b5a5sh_00_odBoxOk 2
      ⟨937, 941, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_200 :
    b5a5sh_00_odBoxOk 2
      ⟨941, 945, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_201 :
    b5a5sh_00_odBoxOk 2
      ⟨945, 949, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_202 :
    b5a5sh_00_odBoxOk 2
      ⟨949, 953, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_203 :
    b5a5sh_00_odBoxOk 2
      ⟨953, 957, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_204 :
    b5a5sh_00_odBoxOk 2
      ⟨957, 961, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_205 :
    b5a5sh_00_odBoxOk 2
      ⟨961, 965, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_206 :
    b5a5sh_00_odBoxOk 2
      ⟨965, 969, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_207 :
    b5a5sh_00_odBoxOk 2
      ⟨969, 973, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_208 :
    b5a5sh_00_odBoxOk 2
      ⟨973, 977, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_209 :
    b5a5sh_00_odBoxOk 2
      ⟨977, 985, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_210 :
    b5a5sh_00_odBoxOk 2
      ⟨985, 993, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_211 :
    b5a5sh_00_odBoxOk 2
      ⟨993, 1001, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_212 :
    b5a5sh_00_odBoxOk 2
      ⟨1001, 1009, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_213 :
    b5a5sh_00_odBoxOk 2
      ⟨1009, 1017, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_214 :
    b5a5sh_00_odBoxOk 2
      ⟨1017, 1025, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_215 :
    b5a5sh_00_odBoxOk 2
      ⟨1025, 1033, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_216 :
    b5a5sh_00_odBoxOk 2
      ⟨1033, 1041, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_217 :
    b5a5sh_00_odBoxOk 2
      ⟨1041, 1049, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_218 :
    b5a5sh_00_odBoxOk 2
      ⟨1049, 1057, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_219 :
    b5a5sh_00_odBoxOk 2
      ⟨1057, 1065, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_220 :
    b5a5sh_00_odBoxOk 2
      ⟨1065, 1073, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_221 :
    b5a5sh_00_odBoxOk 2
      ⟨1073, 1081, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_222 :
    b5a5sh_00_odBoxOk 2
      ⟨1081, 1089, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_223 :
    b5a5sh_00_odBoxOk 2
      ⟨1089, 1097, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_224 :
    b5a5sh_00_odBoxOk 2
      ⟨1097, 1105, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_225 :
    b5a5sh_00_odBoxOk 2
      ⟨1105, 1113, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_226 :
    b5a5sh_00_odBoxOk 2
      ⟨1113, 1121, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_227 :
    b5a5sh_00_odBoxOk 2
      ⟨1121, 1129, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_228 :
    b5a5sh_00_odBoxOk 2
      ⟨1129, 1145, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_229 :
    b5a5sh_00_odBoxOk 2
      ⟨1145, 1161, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_230 :
    b5a5sh_00_odBoxOk 2
      ⟨1161, 1177, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_231 :
    b5a5sh_00_odBoxOk 2
      ⟨1177, 1193, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_232 :
    b5a5sh_00_odBoxOk 2
      ⟨1193, 1209, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_233 :
    b5a5sh_00_odBoxOk 2
      ⟨1209, 1225, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_234 :
    b5a5sh_00_odBoxOk 2
      ⟨1225, 1241, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_235 :
    b5a5sh_00_odBoxOk 2
      ⟨1241, 1257, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_236 :
    b5a5sh_00_odBoxOk 2
      ⟨1257, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_237 :
    b5a5sh_00_odBoxOk 2
      ⟨1273, 1289, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_238 :
    b5a5sh_00_odBoxOk 2
      ⟨1289, 1305, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_239 :
    b5a5sh_00_odBoxOk 2
      ⟨1305, 1321, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_240 :
    b5a5sh_00_odBoxOk 2
      ⟨1321, 1337, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_241 :
    b5a5sh_00_odBoxOk 2
      ⟨1337, 1353, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_242 :
    b5a5sh_00_odBoxOk 2
      ⟨1353, 1369, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_243 :
    b5a5sh_00_odBoxOk 2
      ⟨1369, 1385, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_244 :
    b5a5sh_00_odBoxOk 2
      ⟨1385, 1401, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_245 :
    b5a5sh_00_odBoxOk 2
      ⟨1401, 1417, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_246 :
    b5a5sh_00_odBoxOk 2
      ⟨1417, 1433, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_247 :
    b5a5sh_00_odBoxOk 2
      ⟨1433, 1465, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_248 :
    b5a5sh_00_odBoxOk 2
      ⟨1465, 1497, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_249 :
    b5a5sh_00_odBoxOk 2
      ⟨1497, 1529, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_250 :
    b5a5sh_00_odBoxOk 2
      ⟨1529, 1561, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_251 :
    b5a5sh_00_odBoxOk 2
      ⟨1561, 1593, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_252 :
    b5a5sh_00_odBoxOk 2
      ⟨1593, 1625, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_253 :
    b5a5sh_00_odBoxOk 2
      ⟨1625, 1657, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_254 :
    b5a5sh_00_odBoxOk 2
      ⟨1657, 1689, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_255 :
    b5a5sh_00_odBoxOk 2
      ⟨1689, 1721, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_256 :
    b5a5sh_00_odBoxOk 2
      ⟨1721, 1753, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_257 :
    b5a5sh_00_odBoxOk 2
      ⟨1753, 1785, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_258 :
    b5a5sh_00_odBoxOk 2
      ⟨1785, 1817, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_259 :
    b5a5sh_00_odBoxOk 2
      ⟨1817, 1849, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_260 :
    b5a5sh_00_odBoxOk 2
      ⟨1849, 1881, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_261 :
    b5a5sh_00_odBoxOk 2
      ⟨1881, 1913, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_262 :
    b5a5sh_00_odBoxOk 2
      ⟨1913, 1945, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_263 :
    b5a5sh_00_odBoxOk 2
      ⟨1945, 1977, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_264 :
    b5a5sh_00_odBoxOk 2
      ⟨1977, 2009, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_265 :
    b5a5sh_00_odBoxOk 2
      ⟨2009, 2041, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_266 :
    b5a5sh_00_odBoxOk 2
      ⟨2041, 2105, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_267 :
    b5a5sh_00_odBoxOk 2
      ⟨2105, 2169, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_268 :
    b5a5sh_00_odBoxOk 2
      ⟨2169, 2233, 128, 32, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_269 :
    b5a5sh_00_odBoxOk 2
      ⟨2233, 2297, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_270 :
    b5a5sh_00_odBoxOk 2
      ⟨2297, 2361, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_271 :
    b5a5sh_00_odBoxOk 2
      ⟨2361, 2425, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_272 :
    b5a5sh_00_odBoxOk 2
      ⟨2425, 2489, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_273 :
    b5a5sh_00_odBoxOk 2
      ⟨2489, 2553, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_274 :
    b5a5sh_00_odBoxOk 2
      ⟨2553, 2617, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_275 :
    b5a5sh_00_odBoxOk 2
      ⟨2617, 2681, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_276 :
    b5a5sh_00_odBoxOk 2
      ⟨2681, 2745, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_277 :
    b5a5sh_00_odBoxOk 2
      ⟨2745, 2809, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_278 :
    b5a5sh_00_odBoxOk 2
      ⟨2809, 2873, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_279 :
    b5a5sh_00_odBoxOk 2
      ⟨2873, 2937, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_280 :
    b5a5sh_00_odBoxOk 2
      ⟨2937, 3001, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_281 :
    b5a5sh_00_odBoxOk 2
      ⟨3001, 3065, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_282 :
    b5a5sh_00_odBoxOk 2
      ⟨3065, 3129, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_283 :
    b5a5sh_00_odBoxOk 2
      ⟨3129, 3193, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_284 :
    b5a5sh_00_odBoxOk 2
      ⟨3193, 3321, 128, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_285 :
    b5a5sh_00_odBoxOk 2
      ⟨3321, 3449, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_286 :
    b5a5sh_00_odBoxOk 2
      ⟨3449, 3577, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_287 :
    b5a5sh_00_odBoxOk 2
      ⟨3577, 3705, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_288 :
    b5a5sh_00_odBoxOk 2
      ⟨3705, 3833, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_289 :
    b5a5sh_00_odBoxOk 2
      ⟨3833, 3961, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_290 :
    b5a5sh_00_odBoxOk 2
      ⟨3961, 4089, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_291 :
    b5a5sh_00_odBoxOk 2
      ⟨4089, 4217, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_292 :
    b5a5sh_00_odBoxOk 2
      ⟨4217, 4345, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_293 :
    b5a5sh_00_odBoxOk 2
      ⟨4345, 4473, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_294 :
    b5a5sh_00_odBoxOk 2
      ⟨4473, 4601, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_295 :
    b5a5sh_00_odBoxOk 2
      ⟨4601, 4729, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_296 :
    b5a5sh_00_odBoxOk 2
      ⟨4729, 4857, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_297 :
    b5a5sh_00_odBoxOk 2
      ⟨4857, 4985, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_298 :
    b5a5sh_00_odBoxOk 2
      ⟨4985, 5113, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_299 :
    b5a5sh_00_odBoxOk 2
      ⟨5113, 5241, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_300 :
    b5a5sh_00_odBoxOk 2
      ⟨5241, 5369, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_301 :
    b5a5sh_00_odBoxOk 2
      ⟨5369, 5625, 128, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_302 :
    b5a5sh_00_odBoxOk 2
      ⟨5625, 5881, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_303 :
    b5a5sh_00_odBoxOk 2
      ⟨5881, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5a5sh_00_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 2
      48 1
      533 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 2
      48 1
      3 1 (b5a5sh_00_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_59 <|
  hr
private theorem b5a5sh_00_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 2
      48 1
      653 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 2
      48 1
      533 128 (b5a5sh_00_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_119 <|
  hr
private theorem b5a5sh_00_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 2
      48 1
      861 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 2
      48 1
      653 128 (b5a5sh_00_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_179 <|
  hr
private theorem b5a5sh_00_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 2
      48 1
      1321 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 2
      48 1
      861 128 (b5a5sh_00_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_239 <|
  hr
private theorem b5a5sh_00_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 2
      48 1
      5241 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 2
      48 1
      1321 128 (b5a5sh_00_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_299 <|
  hr
private theorem b5a5sh_00_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 2
      48 1
      5241 128 b5a5sh_00_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5a5sh_00_od2_303 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5a5sh_00_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a5sh_00_pPos b5a5sh_00_pNeg b5a5sh_00_pPosCol b5a5sh_00_pNegCol
      62040 62082 165850 165935 120000 2
      48 1
      3 1 b5a5sh_00_od2_boxes = true :=
  b5a5sh_00_od2_ok_s0 <|
  b5a5sh_00_od2_ok_s1 <|
  b5a5sh_00_od2_ok_s2 <|
  b5a5sh_00_od2_ok_s3 <|
  b5a5sh_00_od2_ok_s4 <|
  b5a5sh_00_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
