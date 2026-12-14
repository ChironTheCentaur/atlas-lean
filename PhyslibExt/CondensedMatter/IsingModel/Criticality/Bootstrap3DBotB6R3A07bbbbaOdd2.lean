/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07bbbbaCore

/-!
# Mixed Odd Chunk 2 for `[0.517656,0.5177]x[1.398875,1.398937]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6r3a_07bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_07bbbba_od2_0 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 0, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_1 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨49, 50, 16, 45, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_2 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 3, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_3 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 3, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_4 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_5 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_6 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_7 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨55, 56, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_8 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_9 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨113, 114, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_10 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨114, 115, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_11 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨115, 116, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_12 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨116, 117, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_13 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨117, 118, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_14 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨236, 237, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_15 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨237, 238, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_16 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_17 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨239, 240, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_18 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨240, 241, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_19 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨241, 242, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_20 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨242, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_21 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_22 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_23 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_24 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_25 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_26 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_27 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_28 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_29 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨251, 252, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_30 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨252, 253, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_31 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨253, 254, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_32 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨254, 255, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_33 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨510, 511, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_34 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨511, 512, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_35 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨512, 513, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_36 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨513, 514, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_37 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨514, 515, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_38 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_39 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_40 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_41 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_42 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨519, 520, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_43 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨520, 521, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_44 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨521, 522, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_45 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨522, 523, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_46 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨523, 524, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_47 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨524, 525, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_48 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨525, 526, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_49 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨526, 527, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_50 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨527, 528, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_51 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨528, 529, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_52 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨529, 530, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_53 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_54 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨531, 532, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_55 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨532, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_56 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨533, 534, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_57 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨534, 535, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_58 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨535, 536, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_59 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨536, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_60 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨537, 538, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_61 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨538, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_62 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨539, 540, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_63 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨540, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_64 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨541, 542, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_65 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨542, 543, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_66 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨543, 544, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_67 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨544, 545, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_68 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨545, 547, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_69 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨547, 549, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_70 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨549, 551, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_71 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨551, 553, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_72 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨553, 555, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_73 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨555, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_74 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨557, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_75 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨559, 561, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_76 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨561, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_77 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨563, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_78 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨565, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_79 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨567, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_80 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨569, 571, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_81 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨571, 573, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_82 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨573, 575, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_83 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨575, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_84 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨577, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_85 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_86 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨581, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_87 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨583, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_88 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨585, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_89 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨587, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_90 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_91 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_92 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_93 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_94 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_95 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_96 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨601, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_97 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨603, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_98 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_99 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨607, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_100 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨609, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_101 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨611, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_102 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_103 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨615, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_104 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨617, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_105 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_106 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_107 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_108 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_109 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_110 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_111 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_112 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_113 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨635, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_114 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨637, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_115 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨639, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_116 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨641, 643, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_117 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨643, 645, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_118 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨645, 647, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_119 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨647, 649, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_120 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨649, 651, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_121 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨651, 653, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_122 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨653, 655, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_123 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨655, 657, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_124 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨657, 659, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_125 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨659, 661, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_126 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨661, 663, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_127 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨663, 665, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_128 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨665, 667, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_129 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨667, 669, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_130 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨669, 671, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_131 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨671, 673, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_132 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨673, 675, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_133 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨675, 677, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_134 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨677, 679, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_135 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨679, 681, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_136 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨681, 683, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_137 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨683, 685, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_138 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨685, 687, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_139 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨687, 689, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_140 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨689, 691, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_141 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨691, 693, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_142 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨693, 695, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_143 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨695, 697, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_144 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨697, 699, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_145 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨699, 701, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_146 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨701, 702, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_147 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨702, 703, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_148 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨703, 704, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_149 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨704, 705, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_150 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨705, 706, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_151 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨706, 707, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_152 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨707, 708, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_153 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨708, 709, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_154 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨709, 710, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_155 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨710, 711, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_156 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨711, 712, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_157 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨712, 713, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_158 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨713, 714, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_159 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨714, 715, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_160 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨715, 716, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_161 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨716, 717, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_162 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨717, 718, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_163 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨718, 719, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_164 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨719, 720, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_165 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨720, 721, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_166 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨721, 722, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_167 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨722, 723, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_168 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨723, 724, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_169 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨724, 725, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_170 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨725, 726, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_171 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨726, 727, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_172 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨727, 728, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_173 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨728, 729, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_174 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨729, 730, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_175 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨730, 731, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_176 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨731, 732, 128, 43, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_177 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨732, 733, 128, 43, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_178 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1466, 1467, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_179 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1467, 1468, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_180 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1468, 1469, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_181 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1469, 1470, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_182 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1470, 1471, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_183 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1471, 1472, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_184 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1472, 1473, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_185 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1473, 1474, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_186 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1474, 1475, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_187 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1475, 1476, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_188 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1476, 1477, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_189 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1477, 1478, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_190 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1478, 1479, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_191 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1479, 1480, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_192 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1480, 1481, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_193 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1481, 1482, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_194 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1482, 1483, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_195 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1483, 1484, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_196 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1484, 1485, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_197 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1485, 1486, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_198 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1486, 1487, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_199 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1487, 1488, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_200 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1488, 1489, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_201 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1489, 1490, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_202 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1490, 1491, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_203 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1491, 1492, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_204 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1492, 1493, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_205 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1493, 1494, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_206 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1494, 1495, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_207 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1495, 1496, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_208 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1496, 1497, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_209 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1497, 1498, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_210 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1498, 1499, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_211 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1499, 1500, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_212 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1500, 1501, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_213 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1501, 1502, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_214 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1502, 1503, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_215 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1503, 1504, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_216 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1504, 1505, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_217 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1505, 1506, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_218 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1506, 1507, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_219 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1507, 1508, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_220 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1508, 1509, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_221 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1509, 1511, 256, 43, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_222 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1511, 1513, 256, 43, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_223 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1513, 1515, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_224 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1515, 1517, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_225 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1517, 1519, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_226 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1519, 1521, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_227 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1521, 1523, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_228 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1523, 1525, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_229 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1525, 1527, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_230 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1527, 1529, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_231 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1529, 1531, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_232 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1531, 1533, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_233 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1533, 1535, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_234 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1535, 1537, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_235 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1537, 1539, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_236 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1539, 1541, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_237 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1541, 1543, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_238 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1543, 1545, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_239 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1545, 1547, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_240 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1547, 1549, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_241 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1549, 1551, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_242 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1551, 1555, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_243 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1555, 1559, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_244 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1559, 1563, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_245 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1563, 1567, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_246 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1567, 1571, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_247 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1571, 1575, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_248 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1575, 1579, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_249 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1579, 1583, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_250 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1583, 1587, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_251 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1587, 1591, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_252 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1591, 1595, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_253 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1595, 1599, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_254 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1599, 1603, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_255 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1603, 1607, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_256 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1607, 1611, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_257 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1611, 1615, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_258 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1615, 1619, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_259 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1619, 1623, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_260 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1623, 1627, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_261 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1627, 1631, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_262 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1631, 1635, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_263 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1635, 1639, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_264 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1639, 1647, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_265 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1647, 1655, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_266 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1655, 1663, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_267 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1663, 1671, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_268 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1671, 1679, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_269 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1679, 1687, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_270 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1687, 1695, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_271 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1695, 1703, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_272 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1703, 1711, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_273 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1711, 1719, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_274 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1719, 1727, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_275 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1727, 1735, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_276 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1735, 1743, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_277 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1743, 1751, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_278 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1751, 1759, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_279 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1759, 1767, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_280 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1767, 1775, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_281 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1775, 1783, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_282 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1783, 1791, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_283 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1791, 1799, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_284 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1799, 1815, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_285 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1815, 1831, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_286 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1831, 1847, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_287 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1847, 1863, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_288 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1863, 1879, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_289 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1879, 1895, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_290 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1895, 1911, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_291 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1911, 1927, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_292 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1927, 1943, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_293 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1943, 1959, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_294 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1959, 1975, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_295 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1975, 1991, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_296 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨1991, 2007, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_297 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2007, 2023, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_298 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2023, 2039, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_299 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2039, 2055, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_300 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2055, 2071, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_301 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2071, 2087, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_302 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2087, 2103, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_303 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2103, 2135, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_304 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2135, 2167, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_305 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2167, 2199, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_306 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2199, 2231, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_307 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2231, 2263, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_308 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2263, 2295, 256, 40, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_309 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2295, 2327, 256, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_310 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2327, 2359, 256, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_311 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2359, 2391, 256, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_312 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2391, 2423, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_313 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2423, 2455, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_314 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2455, 2487, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_315 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2487, 2519, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_316 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2519, 2551, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_317 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2551, 2583, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_318 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2583, 2615, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_319 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2615, 2647, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_320 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2647, 2679, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_321 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2679, 2743, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_322 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2743, 2807, 256, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_323 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2807, 2871, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_324 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2871, 2935, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_325 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2935, 2999, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_326 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨2999, 3063, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_327 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨3063, 3127, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_328 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨3127, 3191, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_329 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨3191, 3255, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_330 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨3255, 3319, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_331 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨3319, 3383, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_332 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨3383, 3447, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_333 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨3447, 3511, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_334 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨3511, 3575, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_335 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨3575, 3639, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_336 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨3639, 3703, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_337 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨3703, 3767, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_338 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨3767, 3831, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_339 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨3831, 3959, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_340 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨3959, 4087, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_341 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨4087, 4215, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_342 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨4215, 4343, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_343 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨4343, 4471, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_344 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨4471, 4599, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_345 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨4599, 4727, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_346 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨4727, 4855, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_347 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨4855, 4983, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_348 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨4983, 5111, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_349 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨5111, 5239, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_350 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨5239, 5367, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_351 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨5367, 5495, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_352 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨5495, 5623, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_353 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨5623, 5751, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_354 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨5751, 5879, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_355 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨5879, 6007, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_356 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨6007, 6135, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_357 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨6135, 6391, 256, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_358 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨6391, 6647, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_359 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨6647, 6903, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_360 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨6903, 7159, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_361 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨7159, 7415, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_362 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨7415, 7671, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_363 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨7671, 7927, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_364 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨7927, 8183, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_365 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨8183, 8439, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_366 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨8439, 8695, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_367 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨8695, 8951, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_368 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨8951, 9207, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_369 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨9207, 9463, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_370 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨9463, 9719, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_371 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨9719, 9975, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_372 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨9975, 10231, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_373 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨10231, 10487, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_374 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨10487, 10743, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_375 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨10743, 11255, 256, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_376 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨11255, 11767, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_377 :
    b6r3a_07bbbba_odBoxOk 2
      ⟨11767, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07bbbba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 2
      48 1
      537 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 2
      48 1
      3 1 (b6r3a_07bbbba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_59 <|
  hr
private theorem b6r3a_07bbbba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 2
      48 1
      649 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 2
      48 1
      537 128 (b6r3a_07bbbba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_119 <|
  hr
private theorem b6r3a_07bbbba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 2
      48 1
      1468 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 2
      48 1
      649 128 (b6r3a_07bbbba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_179 <|
  hr
private theorem b6r3a_07bbbba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 2
      48 1
      1547 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 2
      48 1
      1468 256 (b6r3a_07bbbba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_239 <|
  hr
private theorem b6r3a_07bbbba_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 2
      48 1
      2055 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 2
      48 1
      1547 256 (b6r3a_07bbbba_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_299 <|
  hr
private theorem b6r3a_07bbbba_od2_ok_s5 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 2
      48 1
      6903 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 2
      48 1
      2055 256 (b6r3a_07bbbba_od2_boxes_c5 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_329 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_330 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_331 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_332 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_333 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_334 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_335 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_336 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_337 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_338 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_339 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_340 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_341 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_342 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_343 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_344 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_345 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_346 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_347 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_348 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_349 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_350 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_351 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_352 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_353 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_354 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_355 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_356 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_357 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_358 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_359 <|
  hr
private theorem b6r3a_07bbbba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 2
      48 1
      6903 256 b6r3a_07bbbba_od2_boxes_c6 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_360 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_361 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_362 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_363 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_364 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_365 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_366 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_367 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_368 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_369 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_370 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_371 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_372 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_373 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_374 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_375 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_376 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07bbbba_od2_377 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3a_07bbbba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07bbbba_pPos b6r3a_07bbbba_pNeg b6r3a_07bbbba_pPosCol b6r3a_07bbbba_pNegCol
      82825 82832 223820 223830 160000 2
      48 1
      3 1 b6r3a_07bbbba_od2_boxes = true :=
  b6r3a_07bbbba_od2_ok_s0 <|
  b6r3a_07bbbba_od2_ok_s1 <|
  b6r3a_07bbbba_od2_ok_s2 <|
  b6r3a_07bbbba_od2_ok_s3 <|
  b6r3a_07bbbba_od2_ok_s4 <|
  b6r3a_07bbbba_od2_ok_s5 <|
  b6r3a_07bbbba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
