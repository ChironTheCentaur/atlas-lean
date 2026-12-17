/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q00aCore

/-!
# Mixed Even Chunk 3 for `[0.515,0.5155]x[1.3975,1.398]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9t07q_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_00a_ev6_0 :
    m9t07q_00a_evBoxOk 6 ⟨896, 897, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_1 :
    m9t07q_00a_evBoxOk 6 ⟨897, 898, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_2 :
    m9t07q_00a_evBoxOk 6 ⟨898, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_3 :
    m9t07q_00a_evBoxOk 6 ⟨899, 900, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_4 :
    m9t07q_00a_evBoxOk 6 ⟨900, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_5 :
    m9t07q_00a_evBoxOk 6 ⟨901, 902, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_6 :
    m9t07q_00a_evBoxOk 6 ⟨902, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_7 :
    m9t07q_00a_evBoxOk 6 ⟨903, 904, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_8 :
    m9t07q_00a_evBoxOk 6 ⟨452, 453, 64, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_9 :
    m9t07q_00a_evBoxOk 6 ⟨453, 454, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_10 :
    m9t07q_00a_evBoxOk 6 ⟨454, 455, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_11 :
    m9t07q_00a_evBoxOk 6 ⟨455, 456, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_12 :
    m9t07q_00a_evBoxOk 6 ⟨456, 457, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_13 :
    m9t07q_00a_evBoxOk 6 ⟨457, 458, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_14 :
    m9t07q_00a_evBoxOk 6 ⟨458, 459, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_15 :
    m9t07q_00a_evBoxOk 6 ⟨459, 460, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_16 :
    m9t07q_00a_evBoxOk 6 ⟨460, 461, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_17 :
    m9t07q_00a_evBoxOk 6 ⟨461, 462, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_18 :
    m9t07q_00a_evBoxOk 6 ⟨462, 463, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_19 :
    m9t07q_00a_evBoxOk 6 ⟨463, 464, 64, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_20 :
    m9t07q_00a_evBoxOk 6 ⟨232, 233, 32, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_21 :
    m9t07q_00a_evBoxOk 6 ⟨233, 234, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_22 :
    m9t07q_00a_evBoxOk 6 ⟨234, 235, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_23 :
    m9t07q_00a_evBoxOk 6 ⟨235, 236, 32, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_24 :
    m9t07q_00a_evBoxOk 6 ⟨236, 237, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_25 :
    m9t07q_00a_evBoxOk 6 ⟨237, 238, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_26 :
    m9t07q_00a_evBoxOk 6 ⟨238, 239, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_27 :
    m9t07q_00a_evBoxOk 6 ⟨239, 240, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_28 :
    m9t07q_00a_evBoxOk 6 ⟨240, 241, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_29 :
    m9t07q_00a_evBoxOk 6 ⟨241, 242, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_30 :
    m9t07q_00a_evBoxOk 6 ⟨242, 243, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_31 :
    m9t07q_00a_evBoxOk 6 ⟨243, 244, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_32 :
    m9t07q_00a_evBoxOk 6 ⟨244, 245, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_33 :
    m9t07q_00a_evBoxOk 6 ⟨245, 246, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_34 :
    m9t07q_00a_evBoxOk 6 ⟨246, 247, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_35 :
    m9t07q_00a_evBoxOk 6 ⟨247, 248, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_36 :
    m9t07q_00a_evBoxOk 6 ⟨248, 249, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_37 :
    m9t07q_00a_evBoxOk 6 ⟨249, 250, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_38 :
    m9t07q_00a_evBoxOk 6 ⟨250, 251, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_39 :
    m9t07q_00a_evBoxOk 6 ⟨251, 252, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_40 :
    m9t07q_00a_evBoxOk 6 ⟨252, 253, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_41 :
    m9t07q_00a_evBoxOk 6 ⟨253, 254, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_42 :
    m9t07q_00a_evBoxOk 6 ⟨254, 255, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_43 :
    m9t07q_00a_evBoxOk 6 ⟨255, 256, 32, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_44 :
    m9t07q_00a_evBoxOk 6 ⟨256, 257, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_45 :
    m9t07q_00a_evBoxOk 6 ⟨257, 258, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_46 :
    m9t07q_00a_evBoxOk 6 ⟨258, 259, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_47 :
    m9t07q_00a_evBoxOk 6 ⟨259, 260, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_48 :
    m9t07q_00a_evBoxOk 6 ⟨260, 261, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_49 :
    m9t07q_00a_evBoxOk 6 ⟨261, 262, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_50 :
    m9t07q_00a_evBoxOk 6 ⟨262, 263, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_51 :
    m9t07q_00a_evBoxOk 6 ⟨263, 264, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_52 :
    m9t07q_00a_evBoxOk 6 ⟨264, 265, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_53 :
    m9t07q_00a_evBoxOk 6 ⟨265, 266, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_54 :
    m9t07q_00a_evBoxOk 6 ⟨266, 267, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_55 :
    m9t07q_00a_evBoxOk 6 ⟨534, 535, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_56 :
    m9t07q_00a_evBoxOk 6 ⟨535, 536, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_57 :
    m9t07q_00a_evBoxOk 6 ⟨536, 537, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_58 :
    m9t07q_00a_evBoxOk 6 ⟨537, 538, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_59 :
    m9t07q_00a_evBoxOk 6 ⟨538, 539, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_60 :
    m9t07q_00a_evBoxOk 6 ⟨539, 540, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_61 :
    m9t07q_00a_evBoxOk 6 ⟨540, 541, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_62 :
    m9t07q_00a_evBoxOk 6 ⟨541, 542, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_63 :
    m9t07q_00a_evBoxOk 6 ⟨542, 543, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_64 :
    m9t07q_00a_evBoxOk 6 ⟨543, 544, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_65 :
    m9t07q_00a_evBoxOk 6 ⟨544, 545, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_66 :
    m9t07q_00a_evBoxOk 6 ⟨545, 546, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_67 :
    m9t07q_00a_evBoxOk 6 ⟨546, 547, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_68 :
    m9t07q_00a_evBoxOk 6 ⟨547, 548, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_69 :
    m9t07q_00a_evBoxOk 6 ⟨548, 549, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_70 :
    m9t07q_00a_evBoxOk 6 ⟨549, 550, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_71 :
    m9t07q_00a_evBoxOk 6 ⟨550, 551, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_72 :
    m9t07q_00a_evBoxOk 6 ⟨551, 552, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_73 :
    m9t07q_00a_evBoxOk 6 ⟨552, 553, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_74 :
    m9t07q_00a_evBoxOk 6 ⟨553, 554, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_75 :
    m9t07q_00a_evBoxOk 6 ⟨554, 555, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_76 :
    m9t07q_00a_evBoxOk 6 ⟨555, 556, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_77 :
    m9t07q_00a_evBoxOk 6 ⟨556, 557, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_78 :
    m9t07q_00a_evBoxOk 6 ⟨557, 558, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_79 :
    m9t07q_00a_evBoxOk 6 ⟨558, 559, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_80 :
    m9t07q_00a_evBoxOk 6 ⟨559, 560, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_81 :
    m9t07q_00a_evBoxOk 6 ⟨560, 561, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_82 :
    m9t07q_00a_evBoxOk 6 ⟨561, 562, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_83 :
    m9t07q_00a_evBoxOk 6 ⟨562, 563, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_84 :
    m9t07q_00a_evBoxOk 6 ⟨563, 564, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_85 :
    m9t07q_00a_evBoxOk 6 ⟨564, 565, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_86 :
    m9t07q_00a_evBoxOk 6 ⟨565, 566, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_87 :
    m9t07q_00a_evBoxOk 6 ⟨566, 567, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_88 :
    m9t07q_00a_evBoxOk 6 ⟨567, 568, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_89 :
    m9t07q_00a_evBoxOk 6 ⟨568, 569, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_90 :
    m9t07q_00a_evBoxOk 6 ⟨569, 570, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_91 :
    m9t07q_00a_evBoxOk 6 ⟨570, 571, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_92 :
    m9t07q_00a_evBoxOk 6 ⟨571, 572, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_93 :
    m9t07q_00a_evBoxOk 6 ⟨572, 573, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_94 :
    m9t07q_00a_evBoxOk 6 ⟨573, 574, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_95 :
    m9t07q_00a_evBoxOk 6 ⟨574, 575, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_96 :
    m9t07q_00a_evBoxOk 6 ⟨575, 576, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_97 :
    m9t07q_00a_evBoxOk 6 ⟨576, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_98 :
    m9t07q_00a_evBoxOk 6 ⟨577, 578, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_99 :
    m9t07q_00a_evBoxOk 6 ⟨578, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_100 :
    m9t07q_00a_evBoxOk 6 ⟨579, 580, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_101 :
    m9t07q_00a_evBoxOk 6 ⟨580, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_102 :
    m9t07q_00a_evBoxOk 6 ⟨581, 582, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_103 :
    m9t07q_00a_evBoxOk 6 ⟨582, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_104 :
    m9t07q_00a_evBoxOk 6 ⟨583, 584, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_105 :
    m9t07q_00a_evBoxOk 6 ⟨584, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_106 :
    m9t07q_00a_evBoxOk 6 ⟨585, 586, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_107 :
    m9t07q_00a_evBoxOk 6 ⟨586, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_108 :
    m9t07q_00a_evBoxOk 6 ⟨587, 588, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_109 :
    m9t07q_00a_evBoxOk 6 ⟨588, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_110 :
    m9t07q_00a_evBoxOk 6 ⟨589, 590, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_111 :
    m9t07q_00a_evBoxOk 6 ⟨590, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_112 :
    m9t07q_00a_evBoxOk 6 ⟨591, 593, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_113 :
    m9t07q_00a_evBoxOk 6 ⟨593, 595, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_114 :
    m9t07q_00a_evBoxOk 6 ⟨595, 597, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_115 :
    m9t07q_00a_evBoxOk 6 ⟨597, 599, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_116 :
    m9t07q_00a_evBoxOk 6 ⟨599, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_117 :
    m9t07q_00a_evBoxOk 6 ⟨601, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_118 :
    m9t07q_00a_evBoxOk 6 ⟨603, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_119 :
    m9t07q_00a_evBoxOk 6 ⟨605, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_120 :
    m9t07q_00a_evBoxOk 6 ⟨607, 609, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_121 :
    m9t07q_00a_evBoxOk 6 ⟨609, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_122 :
    m9t07q_00a_evBoxOk 6 ⟨611, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_123 :
    m9t07q_00a_evBoxOk 6 ⟨613, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_124 :
    m9t07q_00a_evBoxOk 6 ⟨615, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_125 :
    m9t07q_00a_evBoxOk 6 ⟨617, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_126 :
    m9t07q_00a_evBoxOk 6 ⟨619, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_127 :
    m9t07q_00a_evBoxOk 6 ⟨621, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_128 :
    m9t07q_00a_evBoxOk 6 ⟨623, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_129 :
    m9t07q_00a_evBoxOk 6 ⟨625, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_130 :
    m9t07q_00a_evBoxOk 6 ⟨627, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_131 :
    m9t07q_00a_evBoxOk 6 ⟨629, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_132 :
    m9t07q_00a_evBoxOk 6 ⟨631, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_133 :
    m9t07q_00a_evBoxOk 6 ⟨633, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_134 :
    m9t07q_00a_evBoxOk 6 ⟨635, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_135 :
    m9t07q_00a_evBoxOk 6 ⟨637, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_136 :
    m9t07q_00a_evBoxOk 6 ⟨639, 641, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_137 :
    m9t07q_00a_evBoxOk 6 ⟨641, 643, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_138 :
    m9t07q_00a_evBoxOk 6 ⟨643, 645, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_139 :
    m9t07q_00a_evBoxOk 6 ⟨645, 647, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_140 :
    m9t07q_00a_evBoxOk 6 ⟨647, 648, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_141 :
    m9t07q_00a_evBoxOk 6 ⟨648, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_142 :
    m9t07q_00a_evBoxOk 6 ⟨649, 650, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_143 :
    m9t07q_00a_evBoxOk 6 ⟨650, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_144 :
    m9t07q_00a_evBoxOk 6 ⟨651, 652, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_145 :
    m9t07q_00a_evBoxOk 6 ⟨652, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_146 :
    m9t07q_00a_evBoxOk 6 ⟨653, 654, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_147 :
    m9t07q_00a_evBoxOk 6 ⟨654, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_148 :
    m9t07q_00a_evBoxOk 6 ⟨655, 656, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_149 :
    m9t07q_00a_evBoxOk 6 ⟨656, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_150 :
    m9t07q_00a_evBoxOk 6 ⟨657, 658, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_151 :
    m9t07q_00a_evBoxOk 6 ⟨658, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_152 :
    m9t07q_00a_evBoxOk 6 ⟨659, 660, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_153 :
    m9t07q_00a_evBoxOk 6 ⟨660, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_154 :
    m9t07q_00a_evBoxOk 6 ⟨661, 662, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_155 :
    m9t07q_00a_evBoxOk 6 ⟨662, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_156 :
    m9t07q_00a_evBoxOk 6 ⟨663, 664, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_157 :
    m9t07q_00a_evBoxOk 6 ⟨664, 665, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_158 :
    m9t07q_00a_evBoxOk 6 ⟨665, 666, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_159 :
    m9t07q_00a_evBoxOk 6 ⟨666, 667, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_160 :
    m9t07q_00a_evBoxOk 6 ⟨667, 668, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_161 :
    m9t07q_00a_evBoxOk 6 ⟨668, 669, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_162 :
    m9t07q_00a_evBoxOk 6 ⟨669, 670, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_163 :
    m9t07q_00a_evBoxOk 6 ⟨670, 671, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_164 :
    m9t07q_00a_evBoxOk 6 ⟨671, 672, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_165 :
    m9t07q_00a_evBoxOk 6 ⟨672, 673, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_166 :
    m9t07q_00a_evBoxOk 6 ⟨673, 674, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_167 :
    m9t07q_00a_evBoxOk 6 ⟨674, 675, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_168 :
    m9t07q_00a_evBoxOk 6 ⟨675, 676, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_169 :
    m9t07q_00a_evBoxOk 6 ⟨1352, 1353, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_170 :
    m9t07q_00a_evBoxOk 6 ⟨1353, 1354, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_171 :
    m9t07q_00a_evBoxOk 6 ⟨1354, 1355, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_172 :
    m9t07q_00a_evBoxOk 6 ⟨1355, 1356, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_173 :
    m9t07q_00a_evBoxOk 6 ⟨1356, 1357, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_174 :
    m9t07q_00a_evBoxOk 6 ⟨1357, 1358, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_175 :
    m9t07q_00a_evBoxOk 6 ⟨1358, 1359, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_176 :
    m9t07q_00a_evBoxOk 6 ⟨1359, 1360, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_177 :
    m9t07q_00a_evBoxOk 6 ⟨1360, 1361, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_178 :
    m9t07q_00a_evBoxOk 6 ⟨1361, 1362, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_179 :
    m9t07q_00a_evBoxOk 6 ⟨1362, 1363, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_180 :
    m9t07q_00a_evBoxOk 6 ⟨1363, 1364, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_181 :
    m9t07q_00a_evBoxOk 6 ⟨1364, 1365, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_182 :
    m9t07q_00a_evBoxOk 6 ⟨1365, 1366, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_183 :
    m9t07q_00a_evBoxOk 6 ⟨1366, 1367, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_184 :
    m9t07q_00a_evBoxOk 6 ⟨1367, 1368, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_185 :
    m9t07q_00a_evBoxOk 6 ⟨1368, 1369, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_186 :
    m9t07q_00a_evBoxOk 6 ⟨1369, 1370, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_187 :
    m9t07q_00a_evBoxOk 6 ⟨1370, 1371, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_188 :
    m9t07q_00a_evBoxOk 6 ⟨1371, 1372, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_189 :
    m9t07q_00a_evBoxOk 6 ⟨1372, 1373, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_190 :
    m9t07q_00a_evBoxOk 6 ⟨1373, 1374, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_191 :
    m9t07q_00a_evBoxOk 6 ⟨1374, 1375, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_192 :
    m9t07q_00a_evBoxOk 6 ⟨1375, 1376, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_193 :
    m9t07q_00a_evBoxOk 6 ⟨1376, 1377, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_194 :
    m9t07q_00a_evBoxOk 6 ⟨1377, 1378, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_195 :
    m9t07q_00a_evBoxOk 6 ⟨1378, 1379, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_196 :
    m9t07q_00a_evBoxOk 6 ⟨1379, 1380, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_197 :
    m9t07q_00a_evBoxOk 6 ⟨1380, 1381, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_198 :
    m9t07q_00a_evBoxOk 6 ⟨1381, 1382, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_199 :
    m9t07q_00a_evBoxOk 6 ⟨1382, 1383, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_200 :
    m9t07q_00a_evBoxOk 6 ⟨1383, 1384, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_201 :
    m9t07q_00a_evBoxOk 6 ⟨1384, 1385, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_202 :
    m9t07q_00a_evBoxOk 6 ⟨1385, 1386, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_203 :
    m9t07q_00a_evBoxOk 6 ⟨1386, 1387, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_204 :
    m9t07q_00a_evBoxOk 6 ⟨1387, 1388, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_205 :
    m9t07q_00a_evBoxOk 6 ⟨1388, 1389, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_206 :
    m9t07q_00a_evBoxOk 6 ⟨1389, 1390, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_207 :
    m9t07q_00a_evBoxOk 6 ⟨1390, 1391, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_208 :
    m9t07q_00a_evBoxOk 6 ⟨1391, 1392, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_209 :
    m9t07q_00a_evBoxOk 6 ⟨1392, 1393, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_210 :
    m9t07q_00a_evBoxOk 6 ⟨1393, 1394, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_211 :
    m9t07q_00a_evBoxOk 6 ⟨1394, 1395, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_212 :
    m9t07q_00a_evBoxOk 6 ⟨1395, 1396, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_213 :
    m9t07q_00a_evBoxOk 6 ⟨1396, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_214 :
    m9t07q_00a_evBoxOk 6 ⟨1397, 1399, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_215 :
    m9t07q_00a_evBoxOk 6 ⟨1399, 1401, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_216 :
    m9t07q_00a_evBoxOk 6 ⟨1401, 1403, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_217 :
    m9t07q_00a_evBoxOk 6 ⟨1403, 1405, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_218 :
    m9t07q_00a_evBoxOk 6 ⟨1405, 1407, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_219 :
    m9t07q_00a_evBoxOk 6 ⟨1407, 1409, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_220 :
    m9t07q_00a_evBoxOk 6 ⟨1409, 1411, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_221 :
    m9t07q_00a_evBoxOk 6 ⟨1411, 1413, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_222 :
    m9t07q_00a_evBoxOk 6 ⟨1413, 1415, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_223 :
    m9t07q_00a_evBoxOk 6 ⟨1415, 1417, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_224 :
    m9t07q_00a_evBoxOk 6 ⟨1417, 1419, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_225 :
    m9t07q_00a_evBoxOk 6 ⟨1419, 1421, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_226 :
    m9t07q_00a_evBoxOk 6 ⟨1421, 1423, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_227 :
    m9t07q_00a_evBoxOk 6 ⟨1423, 1425, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_228 :
    m9t07q_00a_evBoxOk 6 ⟨1425, 1427, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_229 :
    m9t07q_00a_evBoxOk 6 ⟨1427, 1429, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_230 :
    m9t07q_00a_evBoxOk 6 ⟨1429, 1431, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_231 :
    m9t07q_00a_evBoxOk 6 ⟨1431, 1433, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_232 :
    m9t07q_00a_evBoxOk 6 ⟨1433, 1435, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_233 :
    m9t07q_00a_evBoxOk 6 ⟨1435, 1437, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_234 :
    m9t07q_00a_evBoxOk 6 ⟨1437, 1439, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_235 :
    m9t07q_00a_evBoxOk 6 ⟨1439, 1441, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_236 :
    m9t07q_00a_evBoxOk 6 ⟨1441, 1443, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_237 :
    m9t07q_00a_evBoxOk 6 ⟨1443, 1445, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_238 :
    m9t07q_00a_evBoxOk 6 ⟨1445, 1447, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_239 :
    m9t07q_00a_evBoxOk 6 ⟨1447, 1449, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_240 :
    m9t07q_00a_evBoxOk 6 ⟨1449, 1451, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_241 :
    m9t07q_00a_evBoxOk 6 ⟨1451, 1453, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_242 :
    m9t07q_00a_evBoxOk 6 ⟨1453, 1455, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_243 :
    m9t07q_00a_evBoxOk 6 ⟨1455, 1457, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_244 :
    m9t07q_00a_evBoxOk 6 ⟨1457, 1459, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_245 :
    m9t07q_00a_evBoxOk 6 ⟨1459, 1463, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_246 :
    m9t07q_00a_evBoxOk 6 ⟨1463, 1467, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_247 :
    m9t07q_00a_evBoxOk 6 ⟨1467, 1471, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_248 :
    m9t07q_00a_evBoxOk 6 ⟨1471, 1475, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_249 :
    m9t07q_00a_evBoxOk 6 ⟨1475, 1479, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_250 :
    m9t07q_00a_evBoxOk 6 ⟨1479, 1483, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_251 :
    m9t07q_00a_evBoxOk 6 ⟨1483, 1487, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_252 :
    m9t07q_00a_evBoxOk 6 ⟨1487, 1491, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_253 :
    m9t07q_00a_evBoxOk 6 ⟨1491, 1495, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_254 :
    m9t07q_00a_evBoxOk 6 ⟨1495, 1499, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_255 :
    m9t07q_00a_evBoxOk 6 ⟨1499, 1503, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_256 :
    m9t07q_00a_evBoxOk 6 ⟨1503, 1507, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_257 :
    m9t07q_00a_evBoxOk 6 ⟨1507, 1511, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_258 :
    m9t07q_00a_evBoxOk 6 ⟨1511, 1515, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_259 :
    m9t07q_00a_evBoxOk 6 ⟨1515, 1519, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_260 :
    m9t07q_00a_evBoxOk 6 ⟨1519, 1523, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_261 :
    m9t07q_00a_evBoxOk 6 ⟨1523, 1527, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_262 :
    m9t07q_00a_evBoxOk 6 ⟨1527, 1531, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_263 :
    m9t07q_00a_evBoxOk 6 ⟨1531, 1535, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_264 :
    m9t07q_00a_evBoxOk 6 ⟨1535, 1539, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_265 :
    m9t07q_00a_evBoxOk 6 ⟨1539, 1543, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_266 :
    m9t07q_00a_evBoxOk 6 ⟨1543, 1547, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_267 :
    m9t07q_00a_evBoxOk 6 ⟨1547, 1551, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_268 :
    m9t07q_00a_evBoxOk 6 ⟨1551, 1555, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_269 :
    m9t07q_00a_evBoxOk 6 ⟨1555, 1559, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_270 :
    m9t07q_00a_evBoxOk 6 ⟨1559, 1563, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_271 :
    m9t07q_00a_evBoxOk 6 ⟨1563, 1567, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_272 :
    m9t07q_00a_evBoxOk 6 ⟨1567, 1571, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_273 :
    m9t07q_00a_evBoxOk 6 ⟨1571, 1575, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_274 :
    m9t07q_00a_evBoxOk 6 ⟨1575, 1579, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_275 :
    m9t07q_00a_evBoxOk 6 ⟨1579, 1583, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_276 :
    m9t07q_00a_evBoxOk 6 ⟨1583, 1591, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_277 :
    m9t07q_00a_evBoxOk 6 ⟨1591, 1599, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_278 :
    m9t07q_00a_evBoxOk 6 ⟨1599, 1607, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_279 :
    m9t07q_00a_evBoxOk 6 ⟨1607, 1615, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_280 :
    m9t07q_00a_evBoxOk 6 ⟨1615, 1623, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_281 :
    m9t07q_00a_evBoxOk 6 ⟨1623, 1631, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_282 :
    m9t07q_00a_evBoxOk 6 ⟨1631, 1639, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_283 :
    m9t07q_00a_evBoxOk 6 ⟨1639, 1647, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_284 :
    m9t07q_00a_evBoxOk 6 ⟨1647, 1655, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_285 :
    m9t07q_00a_evBoxOk 6 ⟨1655, 1663, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_286 :
    m9t07q_00a_evBoxOk 6 ⟨1663, 1671, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_287 :
    m9t07q_00a_evBoxOk 6 ⟨1671, 1679, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_288 :
    m9t07q_00a_evBoxOk 6 ⟨1679, 1687, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_289 :
    m9t07q_00a_evBoxOk 6 ⟨1687, 1695, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_290 :
    m9t07q_00a_evBoxOk 6 ⟨1695, 1703, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_291 :
    m9t07q_00a_evBoxOk 6 ⟨1703, 1711, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_292 :
    m9t07q_00a_evBoxOk 6 ⟨1711, 1719, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_293 :
    m9t07q_00a_evBoxOk 6 ⟨1719, 1727, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_294 :
    m9t07q_00a_evBoxOk 6 ⟨1727, 1735, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_295 :
    m9t07q_00a_evBoxOk 6 ⟨1735, 1743, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_296 :
    m9t07q_00a_evBoxOk 6 ⟨1743, 1751, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_297 :
    m9t07q_00a_evBoxOk 6 ⟨1751, 1759, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_298 :
    m9t07q_00a_evBoxOk 6 ⟨1759, 1775, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_299 :
    m9t07q_00a_evBoxOk 6 ⟨1775, 1791, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_300 :
    m9t07q_00a_evBoxOk 6 ⟨1791, 1807, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_301 :
    m9t07q_00a_evBoxOk 6 ⟨1807, 1823, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_302 :
    m9t07q_00a_evBoxOk 6 ⟨1823, 1839, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_303 :
    m9t07q_00a_evBoxOk 6 ⟨1839, 1855, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_304 :
    m9t07q_00a_evBoxOk 6 ⟨1855, 1871, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_305 :
    m9t07q_00a_evBoxOk 6 ⟨1871, 1887, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_306 :
    m9t07q_00a_evBoxOk 6 ⟨1887, 1903, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_307 :
    m9t07q_00a_evBoxOk 6 ⟨1903, 1919, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_308 :
    m9t07q_00a_evBoxOk 6 ⟨1919, 1935, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_309 :
    m9t07q_00a_evBoxOk 6 ⟨1935, 1951, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_310 :
    m9t07q_00a_evBoxOk 6 ⟨1951, 1967, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_311 :
    m9t07q_00a_evBoxOk 6 ⟨1967, 1983, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_312 :
    m9t07q_00a_evBoxOk 6 ⟨1983, 1999, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_313 :
    m9t07q_00a_evBoxOk 6 ⟨1999, 2015, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_314 :
    m9t07q_00a_evBoxOk 6 ⟨2015, 2031, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_315 :
    m9t07q_00a_evBoxOk 6 ⟨2031, 2047, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_316 :
    m9t07q_00a_evBoxOk 6 ⟨2047, 2079, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_317 :
    m9t07q_00a_evBoxOk 6 ⟨2079, 2111, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_318 :
    m9t07q_00a_evBoxOk 6 ⟨2111, 2143, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_319 :
    m9t07q_00a_evBoxOk 6 ⟨2143, 2175, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_320 :
    m9t07q_00a_evBoxOk 6 ⟨2175, 2207, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_321 :
    m9t07q_00a_evBoxOk 6 ⟨2207, 2239, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_322 :
    m9t07q_00a_evBoxOk 6 ⟨2239, 2271, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_323 :
    m9t07q_00a_evBoxOk 6 ⟨2271, 2303, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_324 :
    m9t07q_00a_evBoxOk 6 ⟨2303, 2335, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_325 :
    m9t07q_00a_evBoxOk 6 ⟨2335, 2367, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_326 :
    m9t07q_00a_evBoxOk 6 ⟨2367, 2399, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_327 :
    m9t07q_00a_evBoxOk 6 ⟨2399, 2431, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_328 :
    m9t07q_00a_evBoxOk 6 ⟨2431, 2463, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_329 :
    m9t07q_00a_evBoxOk 6 ⟨2463, 2495, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_330 :
    m9t07q_00a_evBoxOk 6 ⟨2495, 2559, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_331 :
    m9t07q_00a_evBoxOk 6 ⟨2559, 2623, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_332 :
    m9t07q_00a_evBoxOk 6 ⟨2623, 2687, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_333 :
    m9t07q_00a_evBoxOk 6 ⟨2687, 2751, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_334 :
    m9t07q_00a_evBoxOk 6 ⟨2751, 2815, 128, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_335 :
    m9t07q_00a_evBoxOk 6 ⟨2815, 2879, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_336 :
    m9t07q_00a_evBoxOk 6 ⟨2879, 2943, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_337 :
    m9t07q_00a_evBoxOk 6 ⟨2943, 3007, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_338 :
    m9t07q_00a_evBoxOk 6 ⟨3007, 3071, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_339 :
    m9t07q_00a_evBoxOk 6 ⟨3071, 3135, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_340 :
    m9t07q_00a_evBoxOk 6 ⟨3135, 3199, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_341 :
    m9t07q_00a_evBoxOk 6 ⟨3199, 3263, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_342 :
    m9t07q_00a_evBoxOk 6 ⟨3263, 3327, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_343 :
    m9t07q_00a_evBoxOk 6 ⟨3327, 3455, 128, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_344 :
    m9t07q_00a_evBoxOk 6 ⟨3455, 3583, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_345 :
    m9t07q_00a_evBoxOk 6 ⟨3583, 3711, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_346 :
    m9t07q_00a_evBoxOk 6 ⟨3711, 3839, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_347 :
    m9t07q_00a_evBoxOk 6 ⟨3839, 3967, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_348 :
    m9t07q_00a_evBoxOk 6 ⟨3967, 4095, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_349 :
    m9t07q_00a_evBoxOk 6 ⟨4095, 4223, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_350 :
    m9t07q_00a_evBoxOk 6 ⟨4223, 4351, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_351 :
    m9t07q_00a_evBoxOk 6 ⟨4351, 4479, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_352 :
    m9t07q_00a_evBoxOk 6 ⟨4479, 4607, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_353 :
    m9t07q_00a_evBoxOk 6 ⟨4607, 4735, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_354 :
    m9t07q_00a_evBoxOk 6 ⟨4735, 4863, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_355 :
    m9t07q_00a_evBoxOk 6 ⟨4863, 4991, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_356 :
    m9t07q_00a_evBoxOk 6 ⟨4991, 5119, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_357 :
    m9t07q_00a_evBoxOk 6 ⟨5119, 5247, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_358 :
    m9t07q_00a_evBoxOk 6 ⟨5247, 5375, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_359 :
    m9t07q_00a_evBoxOk 6 ⟨5375, 5631, 128, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_360 :
    m9t07q_00a_evBoxOk 6 ⟨5631, 5887, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_361 :
    m9t07q_00a_evBoxOk 6 ⟨5887, 6144, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07q_00a_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_m11 m9t07q_00a_m12 m9t07q_00a_m22
      m9t07q_00a_m11Col m9t07q_00a_m12Col m9t07q_00a_m22Col
      m9t07q_00a_hsI m9t07q_00a_hσI m9t07q_00a_heI
      6 48 1
      539 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_m11 m9t07q_00a_m12 m9t07q_00a_m22
      m9t07q_00a_m11Col m9t07q_00a_m12Col m9t07q_00a_m22Col
      m9t07q_00a_hsI m9t07q_00a_hσI m9t07q_00a_heI
      6 48 1
      7 1 (m9t07q_00a_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_59 <|
  hr
private theorem m9t07q_00a_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_m11 m9t07q_00a_m12 m9t07q_00a_m22
      m9t07q_00a_m11Col m9t07q_00a_m12Col m9t07q_00a_m22Col
      m9t07q_00a_hsI m9t07q_00a_hσI m9t07q_00a_heI
      6 48 1
      607 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_m11 m9t07q_00a_m12 m9t07q_00a_m22
      m9t07q_00a_m11Col m9t07q_00a_m12Col m9t07q_00a_m22Col
      m9t07q_00a_hsI m9t07q_00a_hσI m9t07q_00a_heI
      6 48 1
      539 64 (m9t07q_00a_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_119 <|
  hr
private theorem m9t07q_00a_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_m11 m9t07q_00a_m12 m9t07q_00a_m22
      m9t07q_00a_m11Col m9t07q_00a_m12Col m9t07q_00a_m22Col
      m9t07q_00a_hsI m9t07q_00a_hσI m9t07q_00a_heI
      6 48 1
      1363 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_m11 m9t07q_00a_m12 m9t07q_00a_m22
      m9t07q_00a_m11Col m9t07q_00a_m12Col m9t07q_00a_m22Col
      m9t07q_00a_hsI m9t07q_00a_hσI m9t07q_00a_heI
      6 48 1
      607 64 (m9t07q_00a_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_179 <|
  hr
private theorem m9t07q_00a_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_m11 m9t07q_00a_m12 m9t07q_00a_m22
      m9t07q_00a_m11Col m9t07q_00a_m12Col m9t07q_00a_m22Col
      m9t07q_00a_hsI m9t07q_00a_hσI m9t07q_00a_heI
      6 48 1
      1449 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_m11 m9t07q_00a_m12 m9t07q_00a_m22
      m9t07q_00a_m11Col m9t07q_00a_m12Col m9t07q_00a_m22Col
      m9t07q_00a_hsI m9t07q_00a_hσI m9t07q_00a_heI
      6 48 1
      1363 128 (m9t07q_00a_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_239 <|
  hr
private theorem m9t07q_00a_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_m11 m9t07q_00a_m12 m9t07q_00a_m22
      m9t07q_00a_m11Col m9t07q_00a_m12Col m9t07q_00a_m22Col
      m9t07q_00a_hsI m9t07q_00a_hσI m9t07q_00a_heI
      6 48 1
      1791 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_m11 m9t07q_00a_m12 m9t07q_00a_m22
      m9t07q_00a_m11Col m9t07q_00a_m12Col m9t07q_00a_m22Col
      m9t07q_00a_hsI m9t07q_00a_hσI m9t07q_00a_heI
      6 48 1
      1449 128 (m9t07q_00a_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_299 <|
  hr
private theorem m9t07q_00a_ev6_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_m11 m9t07q_00a_m12 m9t07q_00a_m22
      m9t07q_00a_m11Col m9t07q_00a_m12Col m9t07q_00a_m22Col
      m9t07q_00a_hsI m9t07q_00a_hσI m9t07q_00a_heI
      6 48 1
      5631 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_m11 m9t07q_00a_m12 m9t07q_00a_m22
      m9t07q_00a_m11Col m9t07q_00a_m12Col m9t07q_00a_m22Col
      m9t07q_00a_hsI m9t07q_00a_hσI m9t07q_00a_heI
      6 48 1
      1791 128 (m9t07q_00a_ev6_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_359 <|
  hr
private theorem m9t07q_00a_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_m11 m9t07q_00a_m12 m9t07q_00a_m22
      m9t07q_00a_m11Col m9t07q_00a_m12Col m9t07q_00a_m22Col
      m9t07q_00a_hsI m9t07q_00a_hσI m9t07q_00a_heI
      6 48 1
      5631 128 m9t07q_00a_ev6_boxes_c6 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07q_00a_ev6_361 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t07q_00a_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_00a_m11 m9t07q_00a_m12 m9t07q_00a_m22
      m9t07q_00a_m11Col m9t07q_00a_m12Col m9t07q_00a_m22Col
      m9t07q_00a_hsI m9t07q_00a_hσI m9t07q_00a_heI
      6 48 1
      7 1 m9t07q_00a_ev6_boxes = true :=
  m9t07q_00a_ev6_ok_s0 <|
  m9t07q_00a_ev6_ok_s1 <|
  m9t07q_00a_ev6_ok_s2 <|
  m9t07q_00a_ev6_ok_s3 <|
  m9t07q_00a_ev6_ok_s4 <|
  m9t07q_00a_ev6_ok_s5 <|
  m9t07q_00a_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
