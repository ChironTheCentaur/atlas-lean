/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R7B03Core

/-!
# Mixed Odd Chunk 2 for `[0.51805,0.5184]x[1.399915,1.39998]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6r7b_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r7b_03_od2_0 :
    b6r7b_03_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_1 :
    b6r7b_03_odBoxOk 2
      ⟨25, 26, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_2 :
    b6r7b_03_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_3 :
    b6r7b_03_odBoxOk 2
      ⟨53, 54, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_4 :
    b6r7b_03_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_5 :
    b6r7b_03_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_6 :
    b6r7b_03_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_7 :
    b6r7b_03_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_8 :
    b6r7b_03_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_9 :
    b6r7b_03_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_10 :
    b6r7b_03_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_11 :
    b6r7b_03_odBoxOk 2
      ⟨117, 118, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_12 :
    b6r7b_03_odBoxOk 2
      ⟨118, 119, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_13 :
    b6r7b_03_odBoxOk 2
      ⟨119, 120, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_14 :
    b6r7b_03_odBoxOk 2
      ⟨120, 121, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_15 :
    b6r7b_03_odBoxOk 2
      ⟨242, 243, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_16 :
    b6r7b_03_odBoxOk 2
      ⟨243, 244, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_17 :
    b6r7b_03_odBoxOk 2
      ⟨244, 245, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_18 :
    b6r7b_03_odBoxOk 2
      ⟨245, 246, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_19 :
    b6r7b_03_odBoxOk 2
      ⟨246, 247, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_20 :
    b6r7b_03_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_21 :
    b6r7b_03_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_22 :
    b6r7b_03_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_23 :
    b6r7b_03_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_24 :
    b6r7b_03_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_25 :
    b6r7b_03_odBoxOk 2
      ⟨252, 253, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_26 :
    b6r7b_03_odBoxOk 2
      ⟨253, 254, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_27 :
    b6r7b_03_odBoxOk 2
      ⟨508, 509, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_28 :
    b6r7b_03_odBoxOk 2
      ⟨509, 510, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_29 :
    b6r7b_03_odBoxOk 2
      ⟨510, 511, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_30 :
    b6r7b_03_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_31 :
    b6r7b_03_odBoxOk 2
      ⟨512, 513, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_32 :
    b6r7b_03_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_33 :
    b6r7b_03_odBoxOk 2
      ⟨514, 515, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_34 :
    b6r7b_03_odBoxOk 2
      ⟨515, 516, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_35 :
    b6r7b_03_odBoxOk 2
      ⟨516, 517, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_36 :
    b6r7b_03_odBoxOk 2
      ⟨517, 518, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_37 :
    b6r7b_03_odBoxOk 2
      ⟨1036, 1037, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_38 :
    b6r7b_03_odBoxOk 2
      ⟨1037, 1038, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_39 :
    b6r7b_03_odBoxOk 2
      ⟨1038, 1039, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_40 :
    b6r7b_03_odBoxOk 2
      ⟨1039, 1040, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_41 :
    b6r7b_03_odBoxOk 2
      ⟨1040, 1041, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_42 :
    b6r7b_03_odBoxOk 2
      ⟨1041, 1042, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_43 :
    b6r7b_03_odBoxOk 2
      ⟨1042, 1043, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_44 :
    b6r7b_03_odBoxOk 2
      ⟨1043, 1044, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_45 :
    b6r7b_03_odBoxOk 2
      ⟨1044, 1045, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_46 :
    b6r7b_03_odBoxOk 2
      ⟨1045, 1046, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_47 :
    b6r7b_03_odBoxOk 2
      ⟨1046, 1047, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_48 :
    b6r7b_03_odBoxOk 2
      ⟨1047, 1048, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_49 :
    b6r7b_03_odBoxOk 2
      ⟨1048, 1049, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_50 :
    b6r7b_03_odBoxOk 2
      ⟨1049, 1050, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_51 :
    b6r7b_03_odBoxOk 2
      ⟨1050, 1051, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_52 :
    b6r7b_03_odBoxOk 2
      ⟨1051, 1052, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_53 :
    b6r7b_03_odBoxOk 2
      ⟨526, 527, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_54 :
    b6r7b_03_odBoxOk 2
      ⟨527, 528, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_55 :
    b6r7b_03_odBoxOk 2
      ⟨528, 529, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_56 :
    b6r7b_03_odBoxOk 2
      ⟨529, 530, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_57 :
    b6r7b_03_odBoxOk 2
      ⟨530, 531, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_58 :
    b6r7b_03_odBoxOk 2
      ⟨531, 532, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_59 :
    b6r7b_03_odBoxOk 2
      ⟨532, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_60 :
    b6r7b_03_odBoxOk 2
      ⟨533, 534, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_61 :
    b6r7b_03_odBoxOk 2
      ⟨534, 535, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_62 :
    b6r7b_03_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_63 :
    b6r7b_03_odBoxOk 2
      ⟨536, 537, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_64 :
    b6r7b_03_odBoxOk 2
      ⟨537, 539, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_65 :
    b6r7b_03_odBoxOk 2
      ⟨539, 541, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_66 :
    b6r7b_03_odBoxOk 2
      ⟨541, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_67 :
    b6r7b_03_odBoxOk 2
      ⟨543, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_68 :
    b6r7b_03_odBoxOk 2
      ⟨545, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_69 :
    b6r7b_03_odBoxOk 2
      ⟨547, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_70 :
    b6r7b_03_odBoxOk 2
      ⟨549, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_71 :
    b6r7b_03_odBoxOk 2
      ⟨551, 553, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_72 :
    b6r7b_03_odBoxOk 2
      ⟨553, 555, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_73 :
    b6r7b_03_odBoxOk 2
      ⟨555, 557, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_74 :
    b6r7b_03_odBoxOk 2
      ⟨557, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_75 :
    b6r7b_03_odBoxOk 2
      ⟨559, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_76 :
    b6r7b_03_odBoxOk 2
      ⟨561, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_77 :
    b6r7b_03_odBoxOk 2
      ⟨563, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_78 :
    b6r7b_03_odBoxOk 2
      ⟨565, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_79 :
    b6r7b_03_odBoxOk 2
      ⟨567, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_80 :
    b6r7b_03_odBoxOk 2
      ⟨569, 571, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_81 :
    b6r7b_03_odBoxOk 2
      ⟨571, 573, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_82 :
    b6r7b_03_odBoxOk 2
      ⟨573, 575, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_83 :
    b6r7b_03_odBoxOk 2
      ⟨575, 577, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_84 :
    b6r7b_03_odBoxOk 2
      ⟨577, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_85 :
    b6r7b_03_odBoxOk 2
      ⟨579, 581, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_86 :
    b6r7b_03_odBoxOk 2
      ⟨581, 583, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_87 :
    b6r7b_03_odBoxOk 2
      ⟨583, 585, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_88 :
    b6r7b_03_odBoxOk 2
      ⟨585, 587, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_89 :
    b6r7b_03_odBoxOk 2
      ⟨587, 589, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_90 :
    b6r7b_03_odBoxOk 2
      ⟨589, 591, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_91 :
    b6r7b_03_odBoxOk 2
      ⟨591, 593, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_92 :
    b6r7b_03_odBoxOk 2
      ⟨593, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_93 :
    b6r7b_03_odBoxOk 2
      ⟨595, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_94 :
    b6r7b_03_odBoxOk 2
      ⟨597, 599, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_95 :
    b6r7b_03_odBoxOk 2
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_96 :
    b6r7b_03_odBoxOk 2
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_97 :
    b6r7b_03_odBoxOk 2
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_98 :
    b6r7b_03_odBoxOk 2
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_99 :
    b6r7b_03_odBoxOk 2
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_100 :
    b6r7b_03_odBoxOk 2
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_101 :
    b6r7b_03_odBoxOk 2
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_102 :
    b6r7b_03_odBoxOk 2
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_103 :
    b6r7b_03_odBoxOk 2
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_104 :
    b6r7b_03_odBoxOk 2
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_105 :
    b6r7b_03_odBoxOk 2
      ⟨619, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_106 :
    b6r7b_03_odBoxOk 2
      ⟨621, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_107 :
    b6r7b_03_odBoxOk 2
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_108 :
    b6r7b_03_odBoxOk 2
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_109 :
    b6r7b_03_odBoxOk 2
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_110 :
    b6r7b_03_odBoxOk 2
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_111 :
    b6r7b_03_odBoxOk 2
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_112 :
    b6r7b_03_odBoxOk 2
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_113 :
    b6r7b_03_odBoxOk 2
      ⟨635, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_114 :
    b6r7b_03_odBoxOk 2
      ⟨637, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_115 :
    b6r7b_03_odBoxOk 2
      ⟨639, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_116 :
    b6r7b_03_odBoxOk 2
      ⟨641, 643, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_117 :
    b6r7b_03_odBoxOk 2
      ⟨643, 645, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_118 :
    b6r7b_03_odBoxOk 2
      ⟨645, 647, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_119 :
    b6r7b_03_odBoxOk 2
      ⟨647, 649, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_120 :
    b6r7b_03_odBoxOk 2
      ⟨649, 651, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_121 :
    b6r7b_03_odBoxOk 2
      ⟨651, 653, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_122 :
    b6r7b_03_odBoxOk 2
      ⟨653, 655, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_123 :
    b6r7b_03_odBoxOk 2
      ⟨655, 657, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_124 :
    b6r7b_03_odBoxOk 2
      ⟨657, 659, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_125 :
    b6r7b_03_odBoxOk 2
      ⟨659, 661, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_126 :
    b6r7b_03_odBoxOk 2
      ⟨661, 663, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_127 :
    b6r7b_03_odBoxOk 2
      ⟨663, 665, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_128 :
    b6r7b_03_odBoxOk 2
      ⟨665, 667, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_129 :
    b6r7b_03_odBoxOk 2
      ⟨667, 669, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_130 :
    b6r7b_03_odBoxOk 2
      ⟨669, 671, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_131 :
    b6r7b_03_odBoxOk 2
      ⟨671, 673, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_132 :
    b6r7b_03_odBoxOk 2
      ⟨673, 675, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_133 :
    b6r7b_03_odBoxOk 2
      ⟨675, 677, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_134 :
    b6r7b_03_odBoxOk 2
      ⟨677, 679, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_135 :
    b6r7b_03_odBoxOk 2
      ⟨679, 681, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_136 :
    b6r7b_03_odBoxOk 2
      ⟨681, 683, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_137 :
    b6r7b_03_odBoxOk 2
      ⟨683, 685, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_138 :
    b6r7b_03_odBoxOk 2
      ⟨685, 687, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_139 :
    b6r7b_03_odBoxOk 2
      ⟨687, 689, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_140 :
    b6r7b_03_odBoxOk 2
      ⟨689, 691, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_141 :
    b6r7b_03_odBoxOk 2
      ⟨691, 693, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_142 :
    b6r7b_03_odBoxOk 2
      ⟨693, 695, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_143 :
    b6r7b_03_odBoxOk 2
      ⟨695, 697, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_144 :
    b6r7b_03_odBoxOk 2
      ⟨697, 699, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_145 :
    b6r7b_03_odBoxOk 2
      ⟨699, 701, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_146 :
    b6r7b_03_odBoxOk 2
      ⟨701, 703, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_147 :
    b6r7b_03_odBoxOk 2
      ⟨703, 705, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_148 :
    b6r7b_03_odBoxOk 2
      ⟨705, 707, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_149 :
    b6r7b_03_odBoxOk 2
      ⟨707, 709, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_150 :
    b6r7b_03_odBoxOk 2
      ⟨709, 711, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_151 :
    b6r7b_03_odBoxOk 2
      ⟨711, 713, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_152 :
    b6r7b_03_odBoxOk 2
      ⟨713, 715, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_153 :
    b6r7b_03_odBoxOk 2
      ⟨715, 717, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_154 :
    b6r7b_03_odBoxOk 2
      ⟨717, 719, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_155 :
    b6r7b_03_odBoxOk 2
      ⟨719, 721, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_156 :
    b6r7b_03_odBoxOk 2
      ⟨721, 723, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_157 :
    b6r7b_03_odBoxOk 2
      ⟨723, 725, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_158 :
    b6r7b_03_odBoxOk 2
      ⟨725, 729, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_159 :
    b6r7b_03_odBoxOk 2
      ⟨729, 733, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_160 :
    b6r7b_03_odBoxOk 2
      ⟨733, 737, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_161 :
    b6r7b_03_odBoxOk 2
      ⟨737, 741, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_162 :
    b6r7b_03_odBoxOk 2
      ⟨741, 745, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_163 :
    b6r7b_03_odBoxOk 2
      ⟨745, 749, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_164 :
    b6r7b_03_odBoxOk 2
      ⟨749, 753, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_165 :
    b6r7b_03_odBoxOk 2
      ⟨753, 757, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_166 :
    b6r7b_03_odBoxOk 2
      ⟨757, 761, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_167 :
    b6r7b_03_odBoxOk 2
      ⟨761, 765, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_168 :
    b6r7b_03_odBoxOk 2
      ⟨765, 769, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_169 :
    b6r7b_03_odBoxOk 2
      ⟨769, 773, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_170 :
    b6r7b_03_odBoxOk 2
      ⟨773, 777, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_171 :
    b6r7b_03_odBoxOk 2
      ⟨777, 781, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_172 :
    b6r7b_03_odBoxOk 2
      ⟨781, 785, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_173 :
    b6r7b_03_odBoxOk 2
      ⟨785, 789, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_174 :
    b6r7b_03_odBoxOk 2
      ⟨789, 793, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_175 :
    b6r7b_03_odBoxOk 2
      ⟨793, 797, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_176 :
    b6r7b_03_odBoxOk 2
      ⟨797, 801, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_177 :
    b6r7b_03_odBoxOk 2
      ⟨801, 805, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_178 :
    b6r7b_03_odBoxOk 2
      ⟨805, 809, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_179 :
    b6r7b_03_odBoxOk 2
      ⟨809, 817, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_180 :
    b6r7b_03_odBoxOk 2
      ⟨817, 825, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_181 :
    b6r7b_03_odBoxOk 2
      ⟨825, 833, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_182 :
    b6r7b_03_odBoxOk 2
      ⟨833, 841, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_183 :
    b6r7b_03_odBoxOk 2
      ⟨841, 849, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_184 :
    b6r7b_03_odBoxOk 2
      ⟨849, 857, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_185 :
    b6r7b_03_odBoxOk 2
      ⟨857, 865, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_186 :
    b6r7b_03_odBoxOk 2
      ⟨865, 873, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_187 :
    b6r7b_03_odBoxOk 2
      ⟨873, 881, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_188 :
    b6r7b_03_odBoxOk 2
      ⟨881, 889, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_189 :
    b6r7b_03_odBoxOk 2
      ⟨889, 897, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_190 :
    b6r7b_03_odBoxOk 2
      ⟨897, 905, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_191 :
    b6r7b_03_odBoxOk 2
      ⟨905, 913, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_192 :
    b6r7b_03_odBoxOk 2
      ⟨913, 921, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_193 :
    b6r7b_03_odBoxOk 2
      ⟨921, 929, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_194 :
    b6r7b_03_odBoxOk 2
      ⟨929, 937, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_195 :
    b6r7b_03_odBoxOk 2
      ⟨937, 945, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_196 :
    b6r7b_03_odBoxOk 2
      ⟨945, 953, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_197 :
    b6r7b_03_odBoxOk 2
      ⟨953, 961, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_198 :
    b6r7b_03_odBoxOk 2
      ⟨961, 969, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_199 :
    b6r7b_03_odBoxOk 2
      ⟨969, 977, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_200 :
    b6r7b_03_odBoxOk 2
      ⟨977, 985, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_201 :
    b6r7b_03_odBoxOk 2
      ⟨985, 993, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_202 :
    b6r7b_03_odBoxOk 2
      ⟨993, 1009, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_203 :
    b6r7b_03_odBoxOk 2
      ⟨1009, 1025, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_204 :
    b6r7b_03_odBoxOk 2
      ⟨1025, 1041, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_205 :
    b6r7b_03_odBoxOk 2
      ⟨1041, 1057, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_206 :
    b6r7b_03_odBoxOk 2
      ⟨1057, 1073, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_207 :
    b6r7b_03_odBoxOk 2
      ⟨1073, 1089, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_208 :
    b6r7b_03_odBoxOk 2
      ⟨1089, 1105, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_209 :
    b6r7b_03_odBoxOk 2
      ⟨1105, 1121, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_210 :
    b6r7b_03_odBoxOk 2
      ⟨1121, 1137, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_211 :
    b6r7b_03_odBoxOk 2
      ⟨1137, 1153, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_212 :
    b6r7b_03_odBoxOk 2
      ⟨1153, 1169, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_213 :
    b6r7b_03_odBoxOk 2
      ⟨1169, 1185, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_214 :
    b6r7b_03_odBoxOk 2
      ⟨1185, 1201, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_215 :
    b6r7b_03_odBoxOk 2
      ⟨1201, 1217, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_216 :
    b6r7b_03_odBoxOk 2
      ⟨1217, 1233, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_217 :
    b6r7b_03_odBoxOk 2
      ⟨1233, 1249, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_218 :
    b6r7b_03_odBoxOk 2
      ⟨1249, 1265, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_219 :
    b6r7b_03_odBoxOk 2
      ⟨1265, 1281, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_220 :
    b6r7b_03_odBoxOk 2
      ⟨1281, 1297, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_221 :
    b6r7b_03_odBoxOk 2
      ⟨1297, 1329, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_222 :
    b6r7b_03_odBoxOk 2
      ⟨1329, 1361, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_223 :
    b6r7b_03_odBoxOk 2
      ⟨1361, 1393, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_224 :
    b6r7b_03_odBoxOk 2
      ⟨1393, 1425, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_225 :
    b6r7b_03_odBoxOk 2
      ⟨1425, 1457, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_226 :
    b6r7b_03_odBoxOk 2
      ⟨1457, 1489, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_227 :
    b6r7b_03_odBoxOk 2
      ⟨1489, 1521, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_228 :
    b6r7b_03_odBoxOk 2
      ⟨1521, 1553, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_229 :
    b6r7b_03_odBoxOk 2
      ⟨1553, 1585, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_230 :
    b6r7b_03_odBoxOk 2
      ⟨1585, 1617, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_231 :
    b6r7b_03_odBoxOk 2
      ⟨1617, 1649, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_232 :
    b6r7b_03_odBoxOk 2
      ⟨1649, 1681, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_233 :
    b6r7b_03_odBoxOk 2
      ⟨1681, 1713, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_234 :
    b6r7b_03_odBoxOk 2
      ⟨1713, 1745, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_235 :
    b6r7b_03_odBoxOk 2
      ⟨1745, 1777, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_236 :
    b6r7b_03_odBoxOk 2
      ⟨1777, 1809, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_237 :
    b6r7b_03_odBoxOk 2
      ⟨1809, 1873, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_238 :
    b6r7b_03_odBoxOk 2
      ⟨1873, 1937, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_239 :
    b6r7b_03_odBoxOk 2
      ⟨1937, 2001, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_240 :
    b6r7b_03_odBoxOk 2
      ⟨2001, 2065, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_241 :
    b6r7b_03_odBoxOk 2
      ⟨2065, 2129, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_242 :
    b6r7b_03_odBoxOk 2
      ⟨2129, 2193, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_243 :
    b6r7b_03_odBoxOk 2
      ⟨2193, 2257, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_244 :
    b6r7b_03_odBoxOk 2
      ⟨2257, 2321, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_245 :
    b6r7b_03_odBoxOk 2
      ⟨2321, 2385, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_246 :
    b6r7b_03_odBoxOk 2
      ⟨2385, 2449, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_247 :
    b6r7b_03_odBoxOk 2
      ⟨2449, 2513, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_248 :
    b6r7b_03_odBoxOk 2
      ⟨2513, 2577, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_249 :
    b6r7b_03_odBoxOk 2
      ⟨2577, 2641, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_250 :
    b6r7b_03_odBoxOk 2
      ⟨2641, 2705, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_251 :
    b6r7b_03_odBoxOk 2
      ⟨2705, 2833, 128, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_252 :
    b6r7b_03_odBoxOk 2
      ⟨2833, 2961, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_253 :
    b6r7b_03_odBoxOk 2
      ⟨2961, 3089, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_254 :
    b6r7b_03_odBoxOk 2
      ⟨3089, 3217, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_255 :
    b6r7b_03_odBoxOk 2
      ⟨3217, 3345, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_256 :
    b6r7b_03_odBoxOk 2
      ⟨3345, 3473, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_257 :
    b6r7b_03_odBoxOk 2
      ⟨3473, 3601, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_258 :
    b6r7b_03_odBoxOk 2
      ⟨3601, 3729, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_259 :
    b6r7b_03_odBoxOk 2
      ⟨3729, 3857, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_260 :
    b6r7b_03_odBoxOk 2
      ⟨3857, 3985, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_261 :
    b6r7b_03_odBoxOk 2
      ⟨3985, 4113, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_262 :
    b6r7b_03_odBoxOk 2
      ⟨4113, 4241, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_263 :
    b6r7b_03_odBoxOk 2
      ⟨4241, 4369, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_264 :
    b6r7b_03_odBoxOk 2
      ⟨4369, 4497, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_265 :
    b6r7b_03_odBoxOk 2
      ⟨4497, 4753, 128, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_266 :
    b6r7b_03_odBoxOk 2
      ⟨4753, 5009, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_267 :
    b6r7b_03_odBoxOk 2
      ⟨5009, 5265, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_268 :
    b6r7b_03_odBoxOk 2
      ⟨5265, 5521, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_269 :
    b6r7b_03_odBoxOk 2
      ⟨5521, 5777, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_270 :
    b6r7b_03_odBoxOk 2
      ⟨11554, 11921, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_271 :
    b6r7b_03_odBoxOk 2
      ⟨11921, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r7b_03_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 2
      48 1
      533 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 2
      48 1
      3 1 (b6r7b_03_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_59 <|
  hr
private theorem b6r7b_03_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 2
      48 1
      649 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 2
      48 1
      533 128 (b6r7b_03_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_119 <|
  hr
private theorem b6r7b_03_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 2
      48 1
      817 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 2
      48 1
      649 128 (b6r7b_03_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_179 <|
  hr
private theorem b6r7b_03_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 2
      48 1
      2001 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 2
      48 1
      817 128 (b6r7b_03_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_239 <|
  hr
private theorem b6r7b_03_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 2
      48 1
      2001 128 b6r7b_03_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r7b_03_od2_271 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r7b_03_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r7b_03_pPos b6r7b_03_pNeg b6r7b_03_pPosCol b6r7b_03_pNegCol
      103610 103680 279983 279996 200000 2
      48 1
      3 1 b6r7b_03_od2_boxes = true :=
  b6r7b_03_od2_ok_s0 <|
  b6r7b_03_od2_ok_s1 <|
  b6r7b_03_od2_ok_s2 <|
  b6r7b_03_od2_ok_s3 <|
  b6r7b_03_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
