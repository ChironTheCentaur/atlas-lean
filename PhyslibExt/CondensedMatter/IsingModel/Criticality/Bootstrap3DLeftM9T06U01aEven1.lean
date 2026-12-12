/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U01aCore

/-!
# Mixed Even Chunk 1 for `[0.516,0.5165]x[1.396,1.3965]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `m9t06u_01a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06u_01a_ev2_0 :
    m9t06u_01a_evBoxOk 2 ⟨384, 385, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_1 :
    m9t06u_01a_evBoxOk 2 ⟨385, 386, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_2 :
    m9t06u_01a_evBoxOk 2 ⟨386, 387, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_3 :
    m9t06u_01a_evBoxOk 2 ⟨387, 388, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_4 :
    m9t06u_01a_evBoxOk 2 ⟨388, 389, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_5 :
    m9t06u_01a_evBoxOk 2 ⟨389, 390, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_6 :
    m9t06u_01a_evBoxOk 2 ⟨390, 391, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_7 :
    m9t06u_01a_evBoxOk 2 ⟨391, 392, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_8 :
    m9t06u_01a_evBoxOk 2 ⟨392, 393, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_9 :
    m9t06u_01a_evBoxOk 2 ⟨393, 394, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_10 :
    m9t06u_01a_evBoxOk 2 ⟨394, 395, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_11 :
    m9t06u_01a_evBoxOk 2 ⟨395, 396, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_12 :
    m9t06u_01a_evBoxOk 2 ⟨198, 199, 64, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_13 :
    m9t06u_01a_evBoxOk 2 ⟨199, 200, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_14 :
    m9t06u_01a_evBoxOk 2 ⟨200, 201, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_15 :
    m9t06u_01a_evBoxOk 2 ⟨201, 202, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_16 :
    m9t06u_01a_evBoxOk 2 ⟨202, 203, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_17 :
    m9t06u_01a_evBoxOk 2 ⟨203, 205, 64, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_18 :
    m9t06u_01a_evBoxOk 2 ⟨205, 207, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_19 :
    m9t06u_01a_evBoxOk 2 ⟨207, 209, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_20 :
    m9t06u_01a_evBoxOk 2 ⟨209, 211, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_21 :
    m9t06u_01a_evBoxOk 2 ⟨211, 213, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_22 :
    m9t06u_01a_evBoxOk 2 ⟨213, 215, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_23 :
    m9t06u_01a_evBoxOk 2 ⟨215, 217, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_24 :
    m9t06u_01a_evBoxOk 2 ⟨217, 219, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_25 :
    m9t06u_01a_evBoxOk 2 ⟨219, 221, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_26 :
    m9t06u_01a_evBoxOk 2 ⟨221, 223, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_27 :
    m9t06u_01a_evBoxOk 2 ⟨223, 225, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_28 :
    m9t06u_01a_evBoxOk 2 ⟨225, 227, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_29 :
    m9t06u_01a_evBoxOk 2 ⟨227, 229, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_30 :
    m9t06u_01a_evBoxOk 2 ⟨229, 231, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_31 :
    m9t06u_01a_evBoxOk 2 ⟨231, 233, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_32 :
    m9t06u_01a_evBoxOk 2 ⟨233, 235, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_33 :
    m9t06u_01a_evBoxOk 2 ⟨235, 237, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_34 :
    m9t06u_01a_evBoxOk 2 ⟨237, 239, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_35 :
    m9t06u_01a_evBoxOk 2 ⟨239, 241, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_36 :
    m9t06u_01a_evBoxOk 2 ⟨241, 243, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_37 :
    m9t06u_01a_evBoxOk 2 ⟨243, 245, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_38 :
    m9t06u_01a_evBoxOk 2 ⟨245, 247, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_39 :
    m9t06u_01a_evBoxOk 2 ⟨247, 249, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_40 :
    m9t06u_01a_evBoxOk 2 ⟨249, 250, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_41 :
    m9t06u_01a_evBoxOk 2 ⟨250, 251, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_42 :
    m9t06u_01a_evBoxOk 2 ⟨251, 252, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_43 :
    m9t06u_01a_evBoxOk 2 ⟨252, 253, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_44 :
    m9t06u_01a_evBoxOk 2 ⟨253, 254, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_45 :
    m9t06u_01a_evBoxOk 2 ⟨254, 255, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_46 :
    m9t06u_01a_evBoxOk 2 ⟨255, 256, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_47 :
    m9t06u_01a_evBoxOk 2 ⟨256, 257, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_48 :
    m9t06u_01a_evBoxOk 2 ⟨257, 258, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_49 :
    m9t06u_01a_evBoxOk 2 ⟨258, 259, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_50 :
    m9t06u_01a_evBoxOk 2 ⟨259, 260, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_51 :
    m9t06u_01a_evBoxOk 2 ⟨260, 261, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_52 :
    m9t06u_01a_evBoxOk 2 ⟨261, 262, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_53 :
    m9t06u_01a_evBoxOk 2 ⟨524, 525, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_54 :
    m9t06u_01a_evBoxOk 2 ⟨525, 526, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_55 :
    m9t06u_01a_evBoxOk 2 ⟨526, 527, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_56 :
    m9t06u_01a_evBoxOk 2 ⟨527, 528, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_57 :
    m9t06u_01a_evBoxOk 2 ⟨528, 529, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_58 :
    m9t06u_01a_evBoxOk 2 ⟨529, 530, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_59 :
    m9t06u_01a_evBoxOk 2 ⟨530, 531, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_60 :
    m9t06u_01a_evBoxOk 2 ⟨531, 532, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_61 :
    m9t06u_01a_evBoxOk 2 ⟨532, 533, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_62 :
    m9t06u_01a_evBoxOk 2 ⟨533, 534, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_63 :
    m9t06u_01a_evBoxOk 2 ⟨534, 535, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_64 :
    m9t06u_01a_evBoxOk 2 ⟨535, 536, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_65 :
    m9t06u_01a_evBoxOk 2 ⟨536, 537, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_66 :
    m9t06u_01a_evBoxOk 2 ⟨537, 538, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_67 :
    m9t06u_01a_evBoxOk 2 ⟨538, 539, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_68 :
    m9t06u_01a_evBoxOk 2 ⟨539, 540, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_69 :
    m9t06u_01a_evBoxOk 2 ⟨540, 541, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_70 :
    m9t06u_01a_evBoxOk 2 ⟨541, 542, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_71 :
    m9t06u_01a_evBoxOk 2 ⟨542, 543, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_72 :
    m9t06u_01a_evBoxOk 2 ⟨543, 544, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_73 :
    m9t06u_01a_evBoxOk 2 ⟨544, 545, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_74 :
    m9t06u_01a_evBoxOk 2 ⟨545, 546, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_75 :
    m9t06u_01a_evBoxOk 2 ⟨546, 547, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_76 :
    m9t06u_01a_evBoxOk 2 ⟨547, 548, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_77 :
    m9t06u_01a_evBoxOk 2 ⟨548, 549, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_78 :
    m9t06u_01a_evBoxOk 2 ⟨549, 550, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_79 :
    m9t06u_01a_evBoxOk 2 ⟨550, 551, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_80 :
    m9t06u_01a_evBoxOk 2 ⟨551, 552, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_81 :
    m9t06u_01a_evBoxOk 2 ⟨552, 553, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_82 :
    m9t06u_01a_evBoxOk 2 ⟨553, 554, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_83 :
    m9t06u_01a_evBoxOk 2 ⟨554, 555, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_84 :
    m9t06u_01a_evBoxOk 2 ⟨555, 556, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_85 :
    m9t06u_01a_evBoxOk 2 ⟨556, 557, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_86 :
    m9t06u_01a_evBoxOk 2 ⟨557, 558, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_87 :
    m9t06u_01a_evBoxOk 2 ⟨558, 559, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_88 :
    m9t06u_01a_evBoxOk 2 ⟨559, 560, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_89 :
    m9t06u_01a_evBoxOk 2 ⟨560, 561, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_90 :
    m9t06u_01a_evBoxOk 2 ⟨561, 562, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_91 :
    m9t06u_01a_evBoxOk 2 ⟨562, 563, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_92 :
    m9t06u_01a_evBoxOk 2 ⟨563, 565, 128, 22, 10, 2⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_93 :
    m9t06u_01a_evBoxOk 2 ⟨565, 567, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_94 :
    m9t06u_01a_evBoxOk 2 ⟨567, 569, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_95 :
    m9t06u_01a_evBoxOk 2 ⟨569, 571, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_96 :
    m9t06u_01a_evBoxOk 2 ⟨571, 573, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_97 :
    m9t06u_01a_evBoxOk 2 ⟨573, 575, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_98 :
    m9t06u_01a_evBoxOk 2 ⟨575, 577, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_99 :
    m9t06u_01a_evBoxOk 2 ⟨577, 579, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_100 :
    m9t06u_01a_evBoxOk 2 ⟨579, 581, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_101 :
    m9t06u_01a_evBoxOk 2 ⟨581, 583, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_102 :
    m9t06u_01a_evBoxOk 2 ⟨583, 585, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_103 :
    m9t06u_01a_evBoxOk 2 ⟨585, 587, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_104 :
    m9t06u_01a_evBoxOk 2 ⟨587, 589, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_105 :
    m9t06u_01a_evBoxOk 2 ⟨589, 591, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_106 :
    m9t06u_01a_evBoxOk 2 ⟨591, 593, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_107 :
    m9t06u_01a_evBoxOk 2 ⟨593, 595, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_108 :
    m9t06u_01a_evBoxOk 2 ⟨595, 597, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_109 :
    m9t06u_01a_evBoxOk 2 ⟨597, 599, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_110 :
    m9t06u_01a_evBoxOk 2 ⟨599, 601, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_111 :
    m9t06u_01a_evBoxOk 2 ⟨601, 603, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_112 :
    m9t06u_01a_evBoxOk 2 ⟨603, 605, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_113 :
    m9t06u_01a_evBoxOk 2 ⟨605, 607, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_114 :
    m9t06u_01a_evBoxOk 2 ⟨607, 609, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_115 :
    m9t06u_01a_evBoxOk 2 ⟨609, 611, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_116 :
    m9t06u_01a_evBoxOk 2 ⟨611, 613, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_117 :
    m9t06u_01a_evBoxOk 2 ⟨613, 615, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_118 :
    m9t06u_01a_evBoxOk 2 ⟨615, 617, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_119 :
    m9t06u_01a_evBoxOk 2 ⟨617, 619, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_120 :
    m9t06u_01a_evBoxOk 2 ⟨619, 621, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_121 :
    m9t06u_01a_evBoxOk 2 ⟨621, 623, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_122 :
    m9t06u_01a_evBoxOk 2 ⟨623, 625, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_123 :
    m9t06u_01a_evBoxOk 2 ⟨625, 626, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_124 :
    m9t06u_01a_evBoxOk 2 ⟨626, 627, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_125 :
    m9t06u_01a_evBoxOk 2 ⟨627, 628, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_126 :
    m9t06u_01a_evBoxOk 2 ⟨628, 629, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_127 :
    m9t06u_01a_evBoxOk 2 ⟨629, 630, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_128 :
    m9t06u_01a_evBoxOk 2 ⟨630, 631, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_129 :
    m9t06u_01a_evBoxOk 2 ⟨631, 632, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_130 :
    m9t06u_01a_evBoxOk 2 ⟨632, 633, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_131 :
    m9t06u_01a_evBoxOk 2 ⟨633, 634, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_132 :
    m9t06u_01a_evBoxOk 2 ⟨634, 635, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_133 :
    m9t06u_01a_evBoxOk 2 ⟨635, 636, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_134 :
    m9t06u_01a_evBoxOk 2 ⟨636, 637, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_135 :
    m9t06u_01a_evBoxOk 2 ⟨637, 638, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_136 :
    m9t06u_01a_evBoxOk 2 ⟨638, 639, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_137 :
    m9t06u_01a_evBoxOk 2 ⟨639, 640, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_138 :
    m9t06u_01a_evBoxOk 2 ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_139 :
    m9t06u_01a_evBoxOk 2 ⟨641, 642, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_140 :
    m9t06u_01a_evBoxOk 2 ⟨642, 643, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_141 :
    m9t06u_01a_evBoxOk 2 ⟨643, 644, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_142 :
    m9t06u_01a_evBoxOk 2 ⟨644, 645, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_143 :
    m9t06u_01a_evBoxOk 2 ⟨645, 646, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_144 :
    m9t06u_01a_evBoxOk 2 ⟨646, 647, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_145 :
    m9t06u_01a_evBoxOk 2 ⟨647, 648, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_146 :
    m9t06u_01a_evBoxOk 2 ⟨648, 649, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_147 :
    m9t06u_01a_evBoxOk 2 ⟨649, 650, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_148 :
    m9t06u_01a_evBoxOk 2 ⟨650, 651, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_149 :
    m9t06u_01a_evBoxOk 2 ⟨651, 652, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_150 :
    m9t06u_01a_evBoxOk 2 ⟨652, 653, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_151 :
    m9t06u_01a_evBoxOk 2 ⟨653, 654, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_152 :
    m9t06u_01a_evBoxOk 2 ⟨327, 328, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_153 :
    m9t06u_01a_evBoxOk 2 ⟨328, 329, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_154 :
    m9t06u_01a_evBoxOk 2 ⟨329, 330, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_155 :
    m9t06u_01a_evBoxOk 2 ⟨330, 331, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_156 :
    m9t06u_01a_evBoxOk 2 ⟨331, 332, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_157 :
    m9t06u_01a_evBoxOk 2 ⟨332, 333, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_158 :
    m9t06u_01a_evBoxOk 2 ⟨333, 334, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_159 :
    m9t06u_01a_evBoxOk 2 ⟨334, 335, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_160 :
    m9t06u_01a_evBoxOk 2 ⟨335, 336, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_161 :
    m9t06u_01a_evBoxOk 2 ⟨336, 337, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_162 :
    m9t06u_01a_evBoxOk 2 ⟨337, 338, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_163 :
    m9t06u_01a_evBoxOk 2 ⟨338, 339, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_164 :
    m9t06u_01a_evBoxOk 2 ⟨339, 340, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_165 :
    m9t06u_01a_evBoxOk 2 ⟨340, 341, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_166 :
    m9t06u_01a_evBoxOk 2 ⟨341, 342, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_167 :
    m9t06u_01a_evBoxOk 2 ⟨342, 343, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_168 :
    m9t06u_01a_evBoxOk 2 ⟨343, 344, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_169 :
    m9t06u_01a_evBoxOk 2 ⟨344, 345, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_170 :
    m9t06u_01a_evBoxOk 2 ⟨345, 346, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_171 :
    m9t06u_01a_evBoxOk 2 ⟨346, 347, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_172 :
    m9t06u_01a_evBoxOk 2 ⟨347, 348, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_173 :
    m9t06u_01a_evBoxOk 2 ⟨348, 349, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_174 :
    m9t06u_01a_evBoxOk 2 ⟨349, 350, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_175 :
    m9t06u_01a_evBoxOk 2 ⟨350, 351, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_176 :
    m9t06u_01a_evBoxOk 2 ⟨351, 352, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_177 :
    m9t06u_01a_evBoxOk 2 ⟨352, 353, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_178 :
    m9t06u_01a_evBoxOk 2 ⟨706, 707, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_179 :
    m9t06u_01a_evBoxOk 2 ⟨707, 708, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_180 :
    m9t06u_01a_evBoxOk 2 ⟨708, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_181 :
    m9t06u_01a_evBoxOk 2 ⟨709, 710, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_182 :
    m9t06u_01a_evBoxOk 2 ⟨710, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_183 :
    m9t06u_01a_evBoxOk 2 ⟨711, 712, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_184 :
    m9t06u_01a_evBoxOk 2 ⟨712, 713, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_185 :
    m9t06u_01a_evBoxOk 2 ⟨713, 714, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_186 :
    m9t06u_01a_evBoxOk 2 ⟨714, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_187 :
    m9t06u_01a_evBoxOk 2 ⟨715, 716, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_188 :
    m9t06u_01a_evBoxOk 2 ⟨716, 717, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_189 :
    m9t06u_01a_evBoxOk 2 ⟨717, 718, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_190 :
    m9t06u_01a_evBoxOk 2 ⟨718, 719, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_191 :
    m9t06u_01a_evBoxOk 2 ⟨719, 720, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_192 :
    m9t06u_01a_evBoxOk 2 ⟨720, 721, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_193 :
    m9t06u_01a_evBoxOk 2 ⟨721, 722, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_194 :
    m9t06u_01a_evBoxOk 2 ⟨722, 723, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_195 :
    m9t06u_01a_evBoxOk 2 ⟨723, 724, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_196 :
    m9t06u_01a_evBoxOk 2 ⟨724, 725, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_197 :
    m9t06u_01a_evBoxOk 2 ⟨725, 726, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_198 :
    m9t06u_01a_evBoxOk 2 ⟨726, 727, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_199 :
    m9t06u_01a_evBoxOk 2 ⟨727, 728, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_200 :
    m9t06u_01a_evBoxOk 2 ⟨728, 729, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_201 :
    m9t06u_01a_evBoxOk 2 ⟨729, 730, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_202 :
    m9t06u_01a_evBoxOk 2 ⟨730, 731, 128, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_203 :
    m9t06u_01a_evBoxOk 2 ⟨1462, 1463, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_204 :
    m9t06u_01a_evBoxOk 2 ⟨1463, 1464, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_205 :
    m9t06u_01a_evBoxOk 2 ⟨1464, 1465, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_206 :
    m9t06u_01a_evBoxOk 2 ⟨1465, 1467, 256, 22, 10, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_207 :
    m9t06u_01a_evBoxOk 2 ⟨1467, 1469, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_208 :
    m9t06u_01a_evBoxOk 2 ⟨1469, 1471, 256, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_209 :
    m9t06u_01a_evBoxOk 2 ⟨1471, 1473, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_210 :
    m9t06u_01a_evBoxOk 2 ⟨1473, 1475, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_211 :
    m9t06u_01a_evBoxOk 2 ⟨1475, 1477, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_212 :
    m9t06u_01a_evBoxOk 2 ⟨1477, 1479, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_213 :
    m9t06u_01a_evBoxOk 2 ⟨1479, 1481, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_214 :
    m9t06u_01a_evBoxOk 2 ⟨1481, 1483, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_215 :
    m9t06u_01a_evBoxOk 2 ⟨1483, 1485, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_216 :
    m9t06u_01a_evBoxOk 2 ⟨1485, 1487, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_217 :
    m9t06u_01a_evBoxOk 2 ⟨1487, 1489, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_218 :
    m9t06u_01a_evBoxOk 2 ⟨1489, 1491, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_219 :
    m9t06u_01a_evBoxOk 2 ⟨1491, 1493, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_220 :
    m9t06u_01a_evBoxOk 2 ⟨1493, 1495, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_221 :
    m9t06u_01a_evBoxOk 2 ⟨1495, 1497, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_222 :
    m9t06u_01a_evBoxOk 2 ⟨1497, 1499, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_223 :
    m9t06u_01a_evBoxOk 2 ⟨1499, 1501, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_224 :
    m9t06u_01a_evBoxOk 2 ⟨1501, 1503, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_225 :
    m9t06u_01a_evBoxOk 2 ⟨1503, 1505, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_226 :
    m9t06u_01a_evBoxOk 2 ⟨1505, 1507, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_227 :
    m9t06u_01a_evBoxOk 2 ⟨1507, 1509, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_228 :
    m9t06u_01a_evBoxOk 2 ⟨1509, 1513, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_229 :
    m9t06u_01a_evBoxOk 2 ⟨1513, 1517, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_230 :
    m9t06u_01a_evBoxOk 2 ⟨1517, 1521, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_231 :
    m9t06u_01a_evBoxOk 2 ⟨1521, 1525, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_232 :
    m9t06u_01a_evBoxOk 2 ⟨1525, 1529, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_233 :
    m9t06u_01a_evBoxOk 2 ⟨1529, 1533, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_234 :
    m9t06u_01a_evBoxOk 2 ⟨1533, 1537, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_235 :
    m9t06u_01a_evBoxOk 2 ⟨1537, 1541, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_236 :
    m9t06u_01a_evBoxOk 2 ⟨1541, 1545, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_237 :
    m9t06u_01a_evBoxOk 2 ⟨1545, 1549, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_238 :
    m9t06u_01a_evBoxOk 2 ⟨1549, 1553, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_239 :
    m9t06u_01a_evBoxOk 2 ⟨1553, 1557, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_240 :
    m9t06u_01a_evBoxOk 2 ⟨1557, 1561, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_241 :
    m9t06u_01a_evBoxOk 2 ⟨1561, 1565, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_242 :
    m9t06u_01a_evBoxOk 2 ⟨1565, 1569, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_243 :
    m9t06u_01a_evBoxOk 2 ⟨1569, 1573, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_244 :
    m9t06u_01a_evBoxOk 2 ⟨1573, 1577, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_245 :
    m9t06u_01a_evBoxOk 2 ⟨1577, 1581, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_246 :
    m9t06u_01a_evBoxOk 2 ⟨1581, 1585, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_247 :
    m9t06u_01a_evBoxOk 2 ⟨1585, 1589, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_248 :
    m9t06u_01a_evBoxOk 2 ⟨1589, 1593, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_249 :
    m9t06u_01a_evBoxOk 2 ⟨1593, 1601, 256, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_250 :
    m9t06u_01a_evBoxOk 2 ⟨1601, 1609, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_251 :
    m9t06u_01a_evBoxOk 2 ⟨1609, 1617, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_252 :
    m9t06u_01a_evBoxOk 2 ⟨1617, 1625, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_253 :
    m9t06u_01a_evBoxOk 2 ⟨1625, 1633, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_254 :
    m9t06u_01a_evBoxOk 2 ⟨1633, 1641, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_255 :
    m9t06u_01a_evBoxOk 2 ⟨1641, 1649, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_256 :
    m9t06u_01a_evBoxOk 2 ⟨1649, 1657, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_257 :
    m9t06u_01a_evBoxOk 2 ⟨1657, 1665, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_258 :
    m9t06u_01a_evBoxOk 2 ⟨1665, 1673, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_259 :
    m9t06u_01a_evBoxOk 2 ⟨1673, 1681, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_260 :
    m9t06u_01a_evBoxOk 2 ⟨1681, 1689, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_261 :
    m9t06u_01a_evBoxOk 2 ⟨1689, 1697, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_262 :
    m9t06u_01a_evBoxOk 2 ⟨1697, 1705, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_263 :
    m9t06u_01a_evBoxOk 2 ⟨1705, 1713, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_264 :
    m9t06u_01a_evBoxOk 2 ⟨1713, 1721, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_265 :
    m9t06u_01a_evBoxOk 2 ⟨1721, 1729, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_266 :
    m9t06u_01a_evBoxOk 2 ⟨1729, 1737, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_267 :
    m9t06u_01a_evBoxOk 2 ⟨1737, 1745, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_268 :
    m9t06u_01a_evBoxOk 2 ⟨1745, 1753, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_269 :
    m9t06u_01a_evBoxOk 2 ⟨1753, 1761, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_270 :
    m9t06u_01a_evBoxOk 2 ⟨1761, 1769, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_271 :
    m9t06u_01a_evBoxOk 2 ⟨1769, 1777, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_272 :
    m9t06u_01a_evBoxOk 2 ⟨1777, 1785, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_273 :
    m9t06u_01a_evBoxOk 2 ⟨1785, 1793, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_274 :
    m9t06u_01a_evBoxOk 2 ⟨1793, 1801, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_275 :
    m9t06u_01a_evBoxOk 2 ⟨1801, 1809, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_276 :
    m9t06u_01a_evBoxOk 2 ⟨1809, 1817, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_277 :
    m9t06u_01a_evBoxOk 2 ⟨1817, 1825, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_278 :
    m9t06u_01a_evBoxOk 2 ⟨1825, 1833, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_279 :
    m9t06u_01a_evBoxOk 2 ⟨1833, 1849, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_280 :
    m9t06u_01a_evBoxOk 2 ⟨1849, 1865, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_281 :
    m9t06u_01a_evBoxOk 2 ⟨1865, 1881, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_282 :
    m9t06u_01a_evBoxOk 2 ⟨1881, 1897, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_283 :
    m9t06u_01a_evBoxOk 2 ⟨1897, 1913, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_284 :
    m9t06u_01a_evBoxOk 2 ⟨1913, 1929, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_285 :
    m9t06u_01a_evBoxOk 2 ⟨1929, 1945, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_286 :
    m9t06u_01a_evBoxOk 2 ⟨1945, 1961, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_287 :
    m9t06u_01a_evBoxOk 2 ⟨1961, 1977, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_288 :
    m9t06u_01a_evBoxOk 2 ⟨1977, 1993, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_289 :
    m9t06u_01a_evBoxOk 2 ⟨1993, 2009, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_290 :
    m9t06u_01a_evBoxOk 2 ⟨2009, 2025, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_291 :
    m9t06u_01a_evBoxOk 2 ⟨2025, 2041, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_292 :
    m9t06u_01a_evBoxOk 2 ⟨2041, 2049, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_293 :
    m9t06u_01a_evBoxOk 2 ⟨2049, 2057, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_294 :
    m9t06u_01a_evBoxOk 2 ⟨2057, 2065, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_295 :
    m9t06u_01a_evBoxOk 2 ⟨2065, 2073, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_296 :
    m9t06u_01a_evBoxOk 2 ⟨2073, 2081, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_297 :
    m9t06u_01a_evBoxOk 2 ⟨2081, 2089, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_298 :
    m9t06u_01a_evBoxOk 2 ⟨2089, 2097, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_299 :
    m9t06u_01a_evBoxOk 2 ⟨2097, 2105, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_300 :
    m9t06u_01a_evBoxOk 2 ⟨2105, 2113, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_301 :
    m9t06u_01a_evBoxOk 2 ⟨2113, 2121, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_302 :
    m9t06u_01a_evBoxOk 2 ⟨2121, 2129, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_303 :
    m9t06u_01a_evBoxOk 2 ⟨2129, 2137, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_304 :
    m9t06u_01a_evBoxOk 2 ⟨2137, 2145, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_305 :
    m9t06u_01a_evBoxOk 2 ⟨2145, 2153, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_306 :
    m9t06u_01a_evBoxOk 2 ⟨2153, 2161, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_307 :
    m9t06u_01a_evBoxOk 2 ⟨2161, 2169, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_308 :
    m9t06u_01a_evBoxOk 2 ⟨2169, 2177, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_309 :
    m9t06u_01a_evBoxOk 2 ⟨2177, 2185, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_310 :
    m9t06u_01a_evBoxOk 2 ⟨2185, 2193, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_311 :
    m9t06u_01a_evBoxOk 2 ⟨2193, 2201, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_312 :
    m9t06u_01a_evBoxOk 2 ⟨2201, 2209, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_313 :
    m9t06u_01a_evBoxOk 2 ⟨2209, 2217, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_314 :
    m9t06u_01a_evBoxOk 2 ⟨2217, 2225, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_315 :
    m9t06u_01a_evBoxOk 2 ⟨2225, 2233, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_316 :
    m9t06u_01a_evBoxOk 2 ⟨2233, 2241, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_317 :
    m9t06u_01a_evBoxOk 2 ⟨2241, 2249, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_318 :
    m9t06u_01a_evBoxOk 2 ⟨2249, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_319 :
    m9t06u_01a_evBoxOk 2 ⟨2257, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_320 :
    m9t06u_01a_evBoxOk 2 ⟨2265, 2273, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_321 :
    m9t06u_01a_evBoxOk 2 ⟨2273, 2281, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_322 :
    m9t06u_01a_evBoxOk 2 ⟨2281, 2289, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_323 :
    m9t06u_01a_evBoxOk 2 ⟨2289, 2297, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_324 :
    m9t06u_01a_evBoxOk 2 ⟨2297, 2305, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_325 :
    m9t06u_01a_evBoxOk 2 ⟨2305, 2313, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_326 :
    m9t06u_01a_evBoxOk 2 ⟨2313, 2321, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_327 :
    m9t06u_01a_evBoxOk 2 ⟨2321, 2329, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_328 :
    m9t06u_01a_evBoxOk 2 ⟨2329, 2337, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_329 :
    m9t06u_01a_evBoxOk 2 ⟨2337, 2345, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_330 :
    m9t06u_01a_evBoxOk 2 ⟨2345, 2353, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_331 :
    m9t06u_01a_evBoxOk 2 ⟨2353, 2361, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_332 :
    m9t06u_01a_evBoxOk 2 ⟨2361, 2369, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_333 :
    m9t06u_01a_evBoxOk 2 ⟨2369, 2377, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_334 :
    m9t06u_01a_evBoxOk 2 ⟨2377, 2381, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_335 :
    m9t06u_01a_evBoxOk 2 ⟨2381, 2385, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_336 :
    m9t06u_01a_evBoxOk 2 ⟨2385, 2389, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_337 :
    m9t06u_01a_evBoxOk 2 ⟨2389, 2393, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_338 :
    m9t06u_01a_evBoxOk 2 ⟨2393, 2397, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_339 :
    m9t06u_01a_evBoxOk 2 ⟨2397, 2401, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_340 :
    m9t06u_01a_evBoxOk 2 ⟨2401, 2405, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_341 :
    m9t06u_01a_evBoxOk 2 ⟨2405, 2409, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_342 :
    m9t06u_01a_evBoxOk 2 ⟨2409, 2413, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_343 :
    m9t06u_01a_evBoxOk 2 ⟨2413, 2417, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_344 :
    m9t06u_01a_evBoxOk 2 ⟨2417, 2421, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_345 :
    m9t06u_01a_evBoxOk 2 ⟨2421, 2425, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_346 :
    m9t06u_01a_evBoxOk 2 ⟨2425, 2429, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_347 :
    m9t06u_01a_evBoxOk 2 ⟨2429, 2433, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_348 :
    m9t06u_01a_evBoxOk 2 ⟨2433, 2437, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_349 :
    m9t06u_01a_evBoxOk 2 ⟨2437, 2441, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_350 :
    m9t06u_01a_evBoxOk 2 ⟨2441, 2445, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_351 :
    m9t06u_01a_evBoxOk 2 ⟨2445, 2449, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_352 :
    m9t06u_01a_evBoxOk 2 ⟨2449, 2453, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_353 :
    m9t06u_01a_evBoxOk 2 ⟨2453, 2455, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_354 :
    m9t06u_01a_evBoxOk 2 ⟨2455, 2457, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_355 :
    m9t06u_01a_evBoxOk 2 ⟨2457, 2459, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_356 :
    m9t06u_01a_evBoxOk 2 ⟨2459, 2461, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_357 :
    m9t06u_01a_evBoxOk 2 ⟨2461, 2463, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_358 :
    m9t06u_01a_evBoxOk 2 ⟨2463, 2465, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_359 :
    m9t06u_01a_evBoxOk 2 ⟨2465, 2467, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_360 :
    m9t06u_01a_evBoxOk 2 ⟨2467, 2469, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_361 :
    m9t06u_01a_evBoxOk 2 ⟨2469, 2471, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_362 :
    m9t06u_01a_evBoxOk 2 ⟨2471, 2473, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_363 :
    m9t06u_01a_evBoxOk 2 ⟨2473, 2475, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_364 :
    m9t06u_01a_evBoxOk 2 ⟨2475, 2477, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_365 :
    m9t06u_01a_evBoxOk 2 ⟨2477, 2479, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_366 :
    m9t06u_01a_evBoxOk 2 ⟨2479, 2481, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_367 :
    m9t06u_01a_evBoxOk 2 ⟨2481, 2483, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_368 :
    m9t06u_01a_evBoxOk 2 ⟨2483, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_369 :
    m9t06u_01a_evBoxOk 2 ⟨2485, 2487, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_370 :
    m9t06u_01a_evBoxOk 2 ⟨2487, 2489, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_371 :
    m9t06u_01a_evBoxOk 2 ⟨2489, 2491, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_372 :
    m9t06u_01a_evBoxOk 2 ⟨2491, 2493, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_373 :
    m9t06u_01a_evBoxOk 2 ⟨2493, 2495, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_374 :
    m9t06u_01a_evBoxOk 2 ⟨2495, 2497, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_375 :
    m9t06u_01a_evBoxOk 2 ⟨2497, 2499, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_376 :
    m9t06u_01a_evBoxOk 2 ⟨2499, 2501, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_377 :
    m9t06u_01a_evBoxOk 2 ⟨2501, 2503, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_378 :
    m9t06u_01a_evBoxOk 2 ⟨2503, 2505, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_379 :
    m9t06u_01a_evBoxOk 2 ⟨2505, 2507, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_380 :
    m9t06u_01a_evBoxOk 2 ⟨2507, 2509, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_381 :
    m9t06u_01a_evBoxOk 2 ⟨2509, 2511, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_382 :
    m9t06u_01a_evBoxOk 2 ⟨2511, 2515, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_383 :
    m9t06u_01a_evBoxOk 2 ⟨2515, 2519, 256, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_384 :
    m9t06u_01a_evBoxOk 2 ⟨2519, 2523, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_385 :
    m9t06u_01a_evBoxOk 2 ⟨2523, 2527, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_386 :
    m9t06u_01a_evBoxOk 2 ⟨2527, 2531, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_387 :
    m9t06u_01a_evBoxOk 2 ⟨2531, 2535, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_388 :
    m9t06u_01a_evBoxOk 2 ⟨2535, 2539, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_389 :
    m9t06u_01a_evBoxOk 2 ⟨2539, 2543, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_390 :
    m9t06u_01a_evBoxOk 2 ⟨2543, 2547, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_391 :
    m9t06u_01a_evBoxOk 2 ⟨2547, 2551, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_392 :
    m9t06u_01a_evBoxOk 2 ⟨2551, 2555, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_393 :
    m9t06u_01a_evBoxOk 2 ⟨2555, 2559, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_394 :
    m9t06u_01a_evBoxOk 2 ⟨2559, 2563, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_395 :
    m9t06u_01a_evBoxOk 2 ⟨2563, 2567, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_396 :
    m9t06u_01a_evBoxOk 2 ⟨2567, 2571, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_397 :
    m9t06u_01a_evBoxOk 2 ⟨2571, 2575, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_398 :
    m9t06u_01a_evBoxOk 2 ⟨2575, 2579, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_399 :
    m9t06u_01a_evBoxOk 2 ⟨2579, 2583, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_400 :
    m9t06u_01a_evBoxOk 2 ⟨2583, 2587, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_401 :
    m9t06u_01a_evBoxOk 2 ⟨2587, 2591, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_402 :
    m9t06u_01a_evBoxOk 2 ⟨2591, 2595, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_403 :
    m9t06u_01a_evBoxOk 2 ⟨2595, 2599, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_404 :
    m9t06u_01a_evBoxOk 2 ⟨2599, 2603, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_405 :
    m9t06u_01a_evBoxOk 2 ⟨2603, 2611, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_406 :
    m9t06u_01a_evBoxOk 2 ⟨2611, 2619, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_407 :
    m9t06u_01a_evBoxOk 2 ⟨2619, 2627, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_408 :
    m9t06u_01a_evBoxOk 2 ⟨2627, 2635, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_409 :
    m9t06u_01a_evBoxOk 2 ⟨2635, 2643, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_410 :
    m9t06u_01a_evBoxOk 2 ⟨2643, 2651, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_411 :
    m9t06u_01a_evBoxOk 2 ⟨2651, 2659, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_412 :
    m9t06u_01a_evBoxOk 2 ⟨2659, 2667, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_413 :
    m9t06u_01a_evBoxOk 2 ⟨2667, 2675, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_414 :
    m9t06u_01a_evBoxOk 2 ⟨2675, 2683, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_415 :
    m9t06u_01a_evBoxOk 2 ⟨2683, 2691, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_416 :
    m9t06u_01a_evBoxOk 2 ⟨2691, 2699, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_417 :
    m9t06u_01a_evBoxOk 2 ⟨2699, 2707, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_418 :
    m9t06u_01a_evBoxOk 2 ⟨2707, 2715, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_419 :
    m9t06u_01a_evBoxOk 2 ⟨2715, 2723, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_420 :
    m9t06u_01a_evBoxOk 2 ⟨2723, 2731, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_421 :
    m9t06u_01a_evBoxOk 2 ⟨2731, 2739, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_422 :
    m9t06u_01a_evBoxOk 2 ⟨2739, 2747, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_423 :
    m9t06u_01a_evBoxOk 2 ⟨2747, 2755, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_424 :
    m9t06u_01a_evBoxOk 2 ⟨2755, 2763, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_425 :
    m9t06u_01a_evBoxOk 2 ⟨2763, 2771, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_426 :
    m9t06u_01a_evBoxOk 2 ⟨2771, 2779, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_427 :
    m9t06u_01a_evBoxOk 2 ⟨2779, 2787, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_428 :
    m9t06u_01a_evBoxOk 2 ⟨2787, 2795, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_429 :
    m9t06u_01a_evBoxOk 2 ⟨2795, 2803, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_430 :
    m9t06u_01a_evBoxOk 2 ⟨2803, 2811, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_431 :
    m9t06u_01a_evBoxOk 2 ⟨2811, 2819, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_432 :
    m9t06u_01a_evBoxOk 2 ⟨2819, 2827, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_433 :
    m9t06u_01a_evBoxOk 2 ⟨2827, 2835, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_434 :
    m9t06u_01a_evBoxOk 2 ⟨2835, 2843, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_435 :
    m9t06u_01a_evBoxOk 2 ⟨2843, 2851, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_436 :
    m9t06u_01a_evBoxOk 2 ⟨2851, 2867, 256, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_437 :
    m9t06u_01a_evBoxOk 2 ⟨2867, 2883, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_438 :
    m9t06u_01a_evBoxOk 2 ⟨2883, 2899, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_439 :
    m9t06u_01a_evBoxOk 2 ⟨2899, 2915, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_440 :
    m9t06u_01a_evBoxOk 2 ⟨2915, 2931, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_441 :
    m9t06u_01a_evBoxOk 2 ⟨2931, 2947, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_442 :
    m9t06u_01a_evBoxOk 2 ⟨2947, 2963, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_443 :
    m9t06u_01a_evBoxOk 2 ⟨2963, 2979, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_444 :
    m9t06u_01a_evBoxOk 2 ⟨2979, 2995, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_445 :
    m9t06u_01a_evBoxOk 2 ⟨2995, 3011, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_446 :
    m9t06u_01a_evBoxOk 2 ⟨3011, 3027, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_447 :
    m9t06u_01a_evBoxOk 2 ⟨3027, 3043, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_448 :
    m9t06u_01a_evBoxOk 2 ⟨3043, 3059, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_449 :
    m9t06u_01a_evBoxOk 2 ⟨3059, 3075, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_450 :
    m9t06u_01a_evBoxOk 2 ⟨3075, 3091, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_451 :
    m9t06u_01a_evBoxOk 2 ⟨3091, 3107, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_452 :
    m9t06u_01a_evBoxOk 2 ⟨3107, 3123, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_453 :
    m9t06u_01a_evBoxOk 2 ⟨3123, 3139, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_454 :
    m9t06u_01a_evBoxOk 2 ⟨3139, 3155, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_455 :
    m9t06u_01a_evBoxOk 2 ⟨3155, 3171, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_456 :
    m9t06u_01a_evBoxOk 2 ⟨3171, 3187, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_457 :
    m9t06u_01a_evBoxOk 2 ⟨3187, 3203, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_458 :
    m9t06u_01a_evBoxOk 2 ⟨3203, 3219, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_459 :
    m9t06u_01a_evBoxOk 2 ⟨3219, 3235, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_460 :
    m9t06u_01a_evBoxOk 2 ⟨3235, 3251, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_461 :
    m9t06u_01a_evBoxOk 2 ⟨3251, 3267, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_462 :
    m9t06u_01a_evBoxOk 2 ⟨3267, 3283, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_463 :
    m9t06u_01a_evBoxOk 2 ⟨3283, 3299, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_464 :
    m9t06u_01a_evBoxOk 2 ⟨3299, 3331, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_465 :
    m9t06u_01a_evBoxOk 2 ⟨3331, 3363, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_466 :
    m9t06u_01a_evBoxOk 2 ⟨3363, 3395, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_467 :
    m9t06u_01a_evBoxOk 2 ⟨3395, 3427, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_468 :
    m9t06u_01a_evBoxOk 2 ⟨3427, 3459, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_469 :
    m9t06u_01a_evBoxOk 2 ⟨3459, 3491, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_470 :
    m9t06u_01a_evBoxOk 2 ⟨3491, 3523, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_471 :
    m9t06u_01a_evBoxOk 2 ⟨3523, 3555, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_472 :
    m9t06u_01a_evBoxOk 2 ⟨3555, 3587, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_473 :
    m9t06u_01a_evBoxOk 2 ⟨3587, 3619, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_474 :
    m9t06u_01a_evBoxOk 2 ⟨3619, 3651, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_475 :
    m9t06u_01a_evBoxOk 2 ⟨3651, 3683, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_476 :
    m9t06u_01a_evBoxOk 2 ⟨3683, 3715, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_477 :
    m9t06u_01a_evBoxOk 2 ⟨3715, 3747, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_478 :
    m9t06u_01a_evBoxOk 2 ⟨3747, 3779, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_479 :
    m9t06u_01a_evBoxOk 2 ⟨3779, 3811, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_480 :
    m9t06u_01a_evBoxOk 2 ⟨3811, 3843, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_481 :
    m9t06u_01a_evBoxOk 2 ⟨3843, 3875, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_482 :
    m9t06u_01a_evBoxOk 2 ⟨3875, 3907, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_483 :
    m9t06u_01a_evBoxOk 2 ⟨3907, 3939, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_484 :
    m9t06u_01a_evBoxOk 2 ⟨3939, 3971, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_485 :
    m9t06u_01a_evBoxOk 2 ⟨3971, 4035, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_486 :
    m9t06u_01a_evBoxOk 2 ⟨4035, 4099, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_487 :
    m9t06u_01a_evBoxOk 2 ⟨4099, 4163, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_488 :
    m9t06u_01a_evBoxOk 2 ⟨4163, 4227, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_489 :
    m9t06u_01a_evBoxOk 2 ⟨4227, 4291, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_490 :
    m9t06u_01a_evBoxOk 2 ⟨4291, 4355, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_491 :
    m9t06u_01a_evBoxOk 2 ⟨4355, 4419, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_492 :
    m9t06u_01a_evBoxOk 2 ⟨4419, 4483, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_493 :
    m9t06u_01a_evBoxOk 2 ⟨4483, 4547, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_494 :
    m9t06u_01a_evBoxOk 2 ⟨4547, 4611, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_495 :
    m9t06u_01a_evBoxOk 2 ⟨4611, 4675, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_496 :
    m9t06u_01a_evBoxOk 2 ⟨4675, 4739, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_497 :
    m9t06u_01a_evBoxOk 2 ⟨4739, 4803, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_498 :
    m9t06u_01a_evBoxOk 2 ⟨4803, 4867, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_499 :
    m9t06u_01a_evBoxOk 2 ⟨4867, 4931, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_500 :
    m9t06u_01a_evBoxOk 2 ⟨4931, 4995, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_501 :
    m9t06u_01a_evBoxOk 2 ⟨4995, 5059, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_502 :
    m9t06u_01a_evBoxOk 2 ⟨5059, 5187, 256, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_503 :
    m9t06u_01a_evBoxOk 2 ⟨5187, 5315, 256, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_504 :
    m9t06u_01a_evBoxOk 2 ⟨5315, 5443, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_505 :
    m9t06u_01a_evBoxOk 2 ⟨5443, 5571, 256, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_506 :
    m9t06u_01a_evBoxOk 2 ⟨5571, 5699, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_507 :
    m9t06u_01a_evBoxOk 2 ⟨5699, 5827, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_508 :
    m9t06u_01a_evBoxOk 2 ⟨5827, 5955, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_509 :
    m9t06u_01a_evBoxOk 2 ⟨5955, 6083, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_510 :
    m9t06u_01a_evBoxOk 2 ⟨6083, 6211, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_511 :
    m9t06u_01a_evBoxOk 2 ⟨6211, 6339, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_512 :
    m9t06u_01a_evBoxOk 2 ⟨6339, 6467, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_513 :
    m9t06u_01a_evBoxOk 2 ⟨6467, 6595, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_514 :
    m9t06u_01a_evBoxOk 2 ⟨6595, 6723, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_515 :
    m9t06u_01a_evBoxOk 2 ⟨6723, 6851, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_516 :
    m9t06u_01a_evBoxOk 2 ⟨6851, 6979, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_517 :
    m9t06u_01a_evBoxOk 2 ⟨6979, 7107, 256, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_518 :
    m9t06u_01a_evBoxOk 2 ⟨7107, 7363, 256, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_519 :
    m9t06u_01a_evBoxOk 2 ⟨7363, 7619, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_520 :
    m9t06u_01a_evBoxOk 2 ⟨7619, 7875, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_521 :
    m9t06u_01a_evBoxOk 2 ⟨7875, 8131, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_522 :
    m9t06u_01a_evBoxOk 2 ⟨8131, 8387, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_523 :
    m9t06u_01a_evBoxOk 2 ⟨8387, 8643, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_524 :
    m9t06u_01a_evBoxOk 2 ⟨8643, 8899, 256, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_525 :
    m9t06u_01a_evBoxOk 2 ⟨8899, 9155, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_526 :
    m9t06u_01a_evBoxOk 2 ⟨9155, 9411, 256, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_527 :
    m9t06u_01a_evBoxOk 2 ⟨9411, 9667, 256, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_528 :
    m9t06u_01a_evBoxOk 2 ⟨9667, 9923, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_529 :
    m9t06u_01a_evBoxOk 2 ⟨9923, 10179, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_530 :
    m9t06u_01a_evBoxOk 2 ⟨10179, 10435, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_531 :
    m9t06u_01a_evBoxOk 2 ⟨10435, 10691, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_532 :
    m9t06u_01a_evBoxOk 2 ⟨10691, 10947, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_533 :
    m9t06u_01a_evBoxOk 2 ⟨10947, 11203, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_534 :
    m9t06u_01a_evBoxOk 2 ⟨11203, 11715, 256, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_535 :
    m9t06u_01a_evBoxOk 2 ⟨23430, 24003, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_536 :
    m9t06u_01a_evBoxOk 2 ⟨24003, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t06u_01a_ev2_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      531 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      3 1 (m9t06u_01a_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_59 <|
  hr
private theorem m9t06u_01a_ev2_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      619 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      531 128 (m9t06u_01a_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_119 <|
  hr
private theorem m9t06u_01a_ev2_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      708 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      619 128 (m9t06u_01a_ev2_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_179 <|
  hr
private theorem m9t06u_01a_ev2_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      1557 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      708 128 (m9t06u_01a_ev2_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_239 <|
  hr
private theorem m9t06u_01a_ev2_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      2105 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      1557 256 (m9t06u_01a_ev2_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_299 <|
  hr
private theorem m9t06u_01a_ev2_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      2467 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      2105 256 (m9t06u_01a_ev2_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_359 <|
  hr
private theorem m9t06u_01a_ev2_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      2723 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      2467 256 (m9t06u_01a_ev2_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_419 <|
  hr
private theorem m9t06u_01a_ev2_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      3811 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      2723 256 (m9t06u_01a_ev2_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_479 <|
  hr
private theorem m9t06u_01a_ev2_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      3811 256 m9t06u_01a_ev2_boxes_c8 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_495 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_496 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_497 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_498 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_499 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_500 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_501 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_502 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_503 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_504 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_505 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_506 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_507 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_508 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_509 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_510 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_511 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_512 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_513 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_514 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_515 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_516 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_517 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_518 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_519 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_520 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_521 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_522 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_523 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_524 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_525 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_526 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_527 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_528 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_529 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_530 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_531 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_532 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_533 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_534 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_535 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t06u_01a_ev2_536 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t06u_01a_ev2_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01a_m11 m9t06u_01a_m12 m9t06u_01a_m22
      m9t06u_01a_m11Col m9t06u_01a_m12Col m9t06u_01a_m22Col
      m9t06u_01a_hsI m9t06u_01a_hσI m9t06u_01a_heI
      2 48 1
      3 1 m9t06u_01a_ev2_boxes = true :=
  m9t06u_01a_ev2_ok_s0 <|
  m9t06u_01a_ev2_ok_s1 <|
  m9t06u_01a_ev2_ok_s2 <|
  m9t06u_01a_ev2_ok_s3 <|
  m9t06u_01a_ev2_ok_s4 <|
  m9t06u_01a_ev2_ok_s5 <|
  m9t06u_01a_ev2_ok_s6 <|
  m9t06u_01a_ev2_ok_s7 <|
  m9t06u_01a_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
