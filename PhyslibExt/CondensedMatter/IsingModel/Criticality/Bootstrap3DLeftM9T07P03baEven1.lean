/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03baCore

/-!
# Mixed Even Chunk 1 for `[0.5165,0.51675]x[1.397,1.3975]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `m9t07p_03ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_03ba_ev2_0 :
    m9t07p_03ba_evBoxOk 2 ⟨384, 385, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_1 :
    m9t07p_03ba_evBoxOk 2 ⟨385, 387, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_2 :
    m9t07p_03ba_evBoxOk 2 ⟨387, 389, 128, 23, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_3 :
    m9t07p_03ba_evBoxOk 2 ⟨389, 390, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_4 :
    m9t07p_03ba_evBoxOk 2 ⟨390, 391, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_5 :
    m9t07p_03ba_evBoxOk 2 ⟨391, 392, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_6 :
    m9t07p_03ba_evBoxOk 2 ⟨392, 393, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_7 :
    m9t07p_03ba_evBoxOk 2 ⟨393, 394, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_8 :
    m9t07p_03ba_evBoxOk 2 ⟨394, 395, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_9 :
    m9t07p_03ba_evBoxOk 2 ⟨395, 396, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_10 :
    m9t07p_03ba_evBoxOk 2 ⟨198, 199, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_11 :
    m9t07p_03ba_evBoxOk 2 ⟨199, 200, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_12 :
    m9t07p_03ba_evBoxOk 2 ⟨200, 201, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_13 :
    m9t07p_03ba_evBoxOk 2 ⟨201, 202, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_14 :
    m9t07p_03ba_evBoxOk 2 ⟨202, 203, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_15 :
    m9t07p_03ba_evBoxOk 2 ⟨203, 205, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_16 :
    m9t07p_03ba_evBoxOk 2 ⟨205, 207, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_17 :
    m9t07p_03ba_evBoxOk 2 ⟨207, 209, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_18 :
    m9t07p_03ba_evBoxOk 2 ⟨209, 211, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_19 :
    m9t07p_03ba_evBoxOk 2 ⟨211, 213, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_20 :
    m9t07p_03ba_evBoxOk 2 ⟨213, 215, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_21 :
    m9t07p_03ba_evBoxOk 2 ⟨215, 217, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_22 :
    m9t07p_03ba_evBoxOk 2 ⟨217, 219, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_23 :
    m9t07p_03ba_evBoxOk 2 ⟨219, 221, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_24 :
    m9t07p_03ba_evBoxOk 2 ⟨221, 223, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_25 :
    m9t07p_03ba_evBoxOk 2 ⟨223, 227, 64, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_26 :
    m9t07p_03ba_evBoxOk 2 ⟨227, 229, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_27 :
    m9t07p_03ba_evBoxOk 2 ⟨229, 231, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_28 :
    m9t07p_03ba_evBoxOk 2 ⟨231, 233, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_29 :
    m9t07p_03ba_evBoxOk 2 ⟨233, 235, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_30 :
    m9t07p_03ba_evBoxOk 2 ⟨235, 237, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_31 :
    m9t07p_03ba_evBoxOk 2 ⟨237, 239, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_32 :
    m9t07p_03ba_evBoxOk 2 ⟨239, 241, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_33 :
    m9t07p_03ba_evBoxOk 2 ⟨241, 243, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_34 :
    m9t07p_03ba_evBoxOk 2 ⟨243, 245, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_35 :
    m9t07p_03ba_evBoxOk 2 ⟨245, 247, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_36 :
    m9t07p_03ba_evBoxOk 2 ⟨247, 249, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_37 :
    m9t07p_03ba_evBoxOk 2 ⟨249, 251, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_38 :
    m9t07p_03ba_evBoxOk 2 ⟨251, 253, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_39 :
    m9t07p_03ba_evBoxOk 2 ⟨253, 255, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_40 :
    m9t07p_03ba_evBoxOk 2 ⟨255, 257, 64, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_41 :
    m9t07p_03ba_evBoxOk 2 ⟨257, 259, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_42 :
    m9t07p_03ba_evBoxOk 2 ⟨259, 260, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_43 :
    m9t07p_03ba_evBoxOk 2 ⟨260, 261, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_44 :
    m9t07p_03ba_evBoxOk 2 ⟨261, 262, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_45 :
    m9t07p_03ba_evBoxOk 2 ⟨262, 263, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_46 :
    m9t07p_03ba_evBoxOk 2 ⟨263, 264, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_47 :
    m9t07p_03ba_evBoxOk 2 ⟨264, 265, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_48 :
    m9t07p_03ba_evBoxOk 2 ⟨265, 266, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_49 :
    m9t07p_03ba_evBoxOk 2 ⟨266, 267, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_50 :
    m9t07p_03ba_evBoxOk 2 ⟨267, 268, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_51 :
    m9t07p_03ba_evBoxOk 2 ⟨268, 269, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_52 :
    m9t07p_03ba_evBoxOk 2 ⟨269, 270, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_53 :
    m9t07p_03ba_evBoxOk 2 ⟨270, 271, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_54 :
    m9t07p_03ba_evBoxOk 2 ⟨271, 272, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_55 :
    m9t07p_03ba_evBoxOk 2 ⟨272, 273, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_56 :
    m9t07p_03ba_evBoxOk 2 ⟨273, 274, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_57 :
    m9t07p_03ba_evBoxOk 2 ⟨548, 549, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_58 :
    m9t07p_03ba_evBoxOk 2 ⟨549, 550, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_59 :
    m9t07p_03ba_evBoxOk 2 ⟨550, 551, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_60 :
    m9t07p_03ba_evBoxOk 2 ⟨551, 552, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_61 :
    m9t07p_03ba_evBoxOk 2 ⟨552, 553, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_62 :
    m9t07p_03ba_evBoxOk 2 ⟨553, 554, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_63 :
    m9t07p_03ba_evBoxOk 2 ⟨554, 555, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_64 :
    m9t07p_03ba_evBoxOk 2 ⟨555, 556, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_65 :
    m9t07p_03ba_evBoxOk 2 ⟨556, 557, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_66 :
    m9t07p_03ba_evBoxOk 2 ⟨557, 558, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_67 :
    m9t07p_03ba_evBoxOk 2 ⟨558, 559, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_68 :
    m9t07p_03ba_evBoxOk 2 ⟨559, 560, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_69 :
    m9t07p_03ba_evBoxOk 2 ⟨560, 561, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_70 :
    m9t07p_03ba_evBoxOk 2 ⟨561, 562, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_71 :
    m9t07p_03ba_evBoxOk 2 ⟨562, 563, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_72 :
    m9t07p_03ba_evBoxOk 2 ⟨563, 564, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_73 :
    m9t07p_03ba_evBoxOk 2 ⟨564, 565, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_74 :
    m9t07p_03ba_evBoxOk 2 ⟨565, 566, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_75 :
    m9t07p_03ba_evBoxOk 2 ⟨566, 567, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_76 :
    m9t07p_03ba_evBoxOk 2 ⟨567, 568, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_77 :
    m9t07p_03ba_evBoxOk 2 ⟨568, 569, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_78 :
    m9t07p_03ba_evBoxOk 2 ⟨569, 570, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_79 :
    m9t07p_03ba_evBoxOk 2 ⟨570, 571, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_80 :
    m9t07p_03ba_evBoxOk 2 ⟨571, 572, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_81 :
    m9t07p_03ba_evBoxOk 2 ⟨572, 573, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_82 :
    m9t07p_03ba_evBoxOk 2 ⟨573, 574, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_83 :
    m9t07p_03ba_evBoxOk 2 ⟨574, 575, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_84 :
    m9t07p_03ba_evBoxOk 2 ⟨575, 576, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_85 :
    m9t07p_03ba_evBoxOk 2 ⟨576, 577, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_86 :
    m9t07p_03ba_evBoxOk 2 ⟨577, 578, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_87 :
    m9t07p_03ba_evBoxOk 2 ⟨578, 579, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_88 :
    m9t07p_03ba_evBoxOk 2 ⟨579, 580, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_89 :
    m9t07p_03ba_evBoxOk 2 ⟨580, 581, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_90 :
    m9t07p_03ba_evBoxOk 2 ⟨581, 582, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_91 :
    m9t07p_03ba_evBoxOk 2 ⟨291, 292, 64, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_92 :
    m9t07p_03ba_evBoxOk 2 ⟨292, 293, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_93 :
    m9t07p_03ba_evBoxOk 2 ⟨293, 294, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_94 :
    m9t07p_03ba_evBoxOk 2 ⟨294, 295, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_95 :
    m9t07p_03ba_evBoxOk 2 ⟨295, 296, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_96 :
    m9t07p_03ba_evBoxOk 2 ⟨296, 297, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_97 :
    m9t07p_03ba_evBoxOk 2 ⟨297, 298, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_98 :
    m9t07p_03ba_evBoxOk 2 ⟨298, 299, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_99 :
    m9t07p_03ba_evBoxOk 2 ⟨299, 300, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_100 :
    m9t07p_03ba_evBoxOk 2 ⟨300, 301, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_101 :
    m9t07p_03ba_evBoxOk 2 ⟨301, 302, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_102 :
    m9t07p_03ba_evBoxOk 2 ⟨302, 303, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_103 :
    m9t07p_03ba_evBoxOk 2 ⟨303, 304, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_104 :
    m9t07p_03ba_evBoxOk 2 ⟨304, 305, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_105 :
    m9t07p_03ba_evBoxOk 2 ⟨305, 306, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_106 :
    m9t07p_03ba_evBoxOk 2 ⟨306, 307, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_107 :
    m9t07p_03ba_evBoxOk 2 ⟨307, 308, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_108 :
    m9t07p_03ba_evBoxOk 2 ⟨308, 309, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_109 :
    m9t07p_03ba_evBoxOk 2 ⟨309, 310, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_110 :
    m9t07p_03ba_evBoxOk 2 ⟨310, 311, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_111 :
    m9t07p_03ba_evBoxOk 2 ⟨311, 312, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_112 :
    m9t07p_03ba_evBoxOk 2 ⟨312, 313, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_113 :
    m9t07p_03ba_evBoxOk 2 ⟨313, 314, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_114 :
    m9t07p_03ba_evBoxOk 2 ⟨314, 315, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_115 :
    m9t07p_03ba_evBoxOk 2 ⟨315, 316, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_116 :
    m9t07p_03ba_evBoxOk 2 ⟨316, 317, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_117 :
    m9t07p_03ba_evBoxOk 2 ⟨317, 318, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_118 :
    m9t07p_03ba_evBoxOk 2 ⟨318, 319, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_119 :
    m9t07p_03ba_evBoxOk 2 ⟨319, 320, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_120 :
    m9t07p_03ba_evBoxOk 2 ⟨320, 321, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_121 :
    m9t07p_03ba_evBoxOk 2 ⟨321, 322, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_122 :
    m9t07p_03ba_evBoxOk 2 ⟨322, 323, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_123 :
    m9t07p_03ba_evBoxOk 2 ⟨323, 324, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_124 :
    m9t07p_03ba_evBoxOk 2 ⟨324, 325, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_125 :
    m9t07p_03ba_evBoxOk 2 ⟨325, 326, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_126 :
    m9t07p_03ba_evBoxOk 2 ⟨326, 327, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_127 :
    m9t07p_03ba_evBoxOk 2 ⟨327, 328, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_128 :
    m9t07p_03ba_evBoxOk 2 ⟨328, 329, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_129 :
    m9t07p_03ba_evBoxOk 2 ⟨329, 330, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_130 :
    m9t07p_03ba_evBoxOk 2 ⟨330, 331, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_131 :
    m9t07p_03ba_evBoxOk 2 ⟨331, 332, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_132 :
    m9t07p_03ba_evBoxOk 2 ⟨332, 333, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_133 :
    m9t07p_03ba_evBoxOk 2 ⟨333, 334, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_134 :
    m9t07p_03ba_evBoxOk 2 ⟨334, 335, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_135 :
    m9t07p_03ba_evBoxOk 2 ⟨335, 336, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_136 :
    m9t07p_03ba_evBoxOk 2 ⟨336, 337, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_137 :
    m9t07p_03ba_evBoxOk 2 ⟨337, 338, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_138 :
    m9t07p_03ba_evBoxOk 2 ⟨338, 339, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_139 :
    m9t07p_03ba_evBoxOk 2 ⟨339, 340, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_140 :
    m9t07p_03ba_evBoxOk 2 ⟨340, 341, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_141 :
    m9t07p_03ba_evBoxOk 2 ⟨341, 342, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_142 :
    m9t07p_03ba_evBoxOk 2 ⟨342, 343, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_143 :
    m9t07p_03ba_evBoxOk 2 ⟨343, 344, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_144 :
    m9t07p_03ba_evBoxOk 2 ⟨344, 345, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_145 :
    m9t07p_03ba_evBoxOk 2 ⟨345, 346, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_146 :
    m9t07p_03ba_evBoxOk 2 ⟨346, 347, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_147 :
    m9t07p_03ba_evBoxOk 2 ⟨347, 348, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_148 :
    m9t07p_03ba_evBoxOk 2 ⟨348, 349, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_149 :
    m9t07p_03ba_evBoxOk 2 ⟨349, 350, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_150 :
    m9t07p_03ba_evBoxOk 2 ⟨350, 351, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_151 :
    m9t07p_03ba_evBoxOk 2 ⟨351, 352, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_152 :
    m9t07p_03ba_evBoxOk 2 ⟨704, 705, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_153 :
    m9t07p_03ba_evBoxOk 2 ⟨705, 706, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_154 :
    m9t07p_03ba_evBoxOk 2 ⟨706, 707, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_155 :
    m9t07p_03ba_evBoxOk 2 ⟨707, 708, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_156 :
    m9t07p_03ba_evBoxOk 2 ⟨708, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_157 :
    m9t07p_03ba_evBoxOk 2 ⟨709, 710, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_158 :
    m9t07p_03ba_evBoxOk 2 ⟨710, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_159 :
    m9t07p_03ba_evBoxOk 2 ⟨711, 712, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_160 :
    m9t07p_03ba_evBoxOk 2 ⟨712, 713, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_161 :
    m9t07p_03ba_evBoxOk 2 ⟨713, 714, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_162 :
    m9t07p_03ba_evBoxOk 2 ⟨714, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_163 :
    m9t07p_03ba_evBoxOk 2 ⟨715, 716, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_164 :
    m9t07p_03ba_evBoxOk 2 ⟨716, 717, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_165 :
    m9t07p_03ba_evBoxOk 2 ⟨717, 718, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_166 :
    m9t07p_03ba_evBoxOk 2 ⟨718, 719, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_167 :
    m9t07p_03ba_evBoxOk 2 ⟨719, 720, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_168 :
    m9t07p_03ba_evBoxOk 2 ⟨720, 721, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_169 :
    m9t07p_03ba_evBoxOk 2 ⟨721, 722, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_170 :
    m9t07p_03ba_evBoxOk 2 ⟨722, 723, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_171 :
    m9t07p_03ba_evBoxOk 2 ⟨1446, 1447, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_172 :
    m9t07p_03ba_evBoxOk 2 ⟨1447, 1448, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_173 :
    m9t07p_03ba_evBoxOk 2 ⟨1448, 1449, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_174 :
    m9t07p_03ba_evBoxOk 2 ⟨1449, 1450, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_175 :
    m9t07p_03ba_evBoxOk 2 ⟨1450, 1451, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_176 :
    m9t07p_03ba_evBoxOk 2 ⟨1451, 1452, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_177 :
    m9t07p_03ba_evBoxOk 2 ⟨1452, 1453, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_178 :
    m9t07p_03ba_evBoxOk 2 ⟨1453, 1454, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_179 :
    m9t07p_03ba_evBoxOk 2 ⟨1454, 1455, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_180 :
    m9t07p_03ba_evBoxOk 2 ⟨1455, 1456, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_181 :
    m9t07p_03ba_evBoxOk 2 ⟨1456, 1457, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_182 :
    m9t07p_03ba_evBoxOk 2 ⟨1457, 1458, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_183 :
    m9t07p_03ba_evBoxOk 2 ⟨1458, 1459, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_184 :
    m9t07p_03ba_evBoxOk 2 ⟨1459, 1460, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_185 :
    m9t07p_03ba_evBoxOk 2 ⟨1460, 1461, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_186 :
    m9t07p_03ba_evBoxOk 2 ⟨1461, 1462, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_187 :
    m9t07p_03ba_evBoxOk 2 ⟨1462, 1463, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_188 :
    m9t07p_03ba_evBoxOk 2 ⟨1463, 1465, 256, 22, 9, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_189 :
    m9t07p_03ba_evBoxOk 2 ⟨1465, 1467, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_190 :
    m9t07p_03ba_evBoxOk 2 ⟨1467, 1469, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_191 :
    m9t07p_03ba_evBoxOk 2 ⟨1469, 1471, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_192 :
    m9t07p_03ba_evBoxOk 2 ⟨1471, 1473, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_193 :
    m9t07p_03ba_evBoxOk 2 ⟨1473, 1475, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_194 :
    m9t07p_03ba_evBoxOk 2 ⟨1475, 1477, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_195 :
    m9t07p_03ba_evBoxOk 2 ⟨1477, 1479, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_196 :
    m9t07p_03ba_evBoxOk 2 ⟨1479, 1481, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_197 :
    m9t07p_03ba_evBoxOk 2 ⟨1481, 1483, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_198 :
    m9t07p_03ba_evBoxOk 2 ⟨1483, 1485, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_199 :
    m9t07p_03ba_evBoxOk 2 ⟨1485, 1487, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_200 :
    m9t07p_03ba_evBoxOk 2 ⟨1487, 1489, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_201 :
    m9t07p_03ba_evBoxOk 2 ⟨1489, 1491, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_202 :
    m9t07p_03ba_evBoxOk 2 ⟨1491, 1493, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_203 :
    m9t07p_03ba_evBoxOk 2 ⟨1493, 1495, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_204 :
    m9t07p_03ba_evBoxOk 2 ⟨1495, 1497, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_205 :
    m9t07p_03ba_evBoxOk 2 ⟨1497, 1501, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_206 :
    m9t07p_03ba_evBoxOk 2 ⟨1501, 1505, 256, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_207 :
    m9t07p_03ba_evBoxOk 2 ⟨1505, 1509, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_208 :
    m9t07p_03ba_evBoxOk 2 ⟨1509, 1513, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_209 :
    m9t07p_03ba_evBoxOk 2 ⟨1513, 1517, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_210 :
    m9t07p_03ba_evBoxOk 2 ⟨1517, 1521, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_211 :
    m9t07p_03ba_evBoxOk 2 ⟨1521, 1525, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_212 :
    m9t07p_03ba_evBoxOk 2 ⟨1525, 1529, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_213 :
    m9t07p_03ba_evBoxOk 2 ⟨1529, 1533, 256, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_214 :
    m9t07p_03ba_evBoxOk 2 ⟨1533, 1537, 256, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_215 :
    m9t07p_03ba_evBoxOk 2 ⟨1537, 1541, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_216 :
    m9t07p_03ba_evBoxOk 2 ⟨1541, 1545, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_217 :
    m9t07p_03ba_evBoxOk 2 ⟨1545, 1549, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_218 :
    m9t07p_03ba_evBoxOk 2 ⟨1549, 1553, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_219 :
    m9t07p_03ba_evBoxOk 2 ⟨1553, 1557, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_220 :
    m9t07p_03ba_evBoxOk 2 ⟨1557, 1561, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_221 :
    m9t07p_03ba_evBoxOk 2 ⟨1561, 1565, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_222 :
    m9t07p_03ba_evBoxOk 2 ⟨1565, 1569, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_223 :
    m9t07p_03ba_evBoxOk 2 ⟨1569, 1577, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_224 :
    m9t07p_03ba_evBoxOk 2 ⟨1577, 1585, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_225 :
    m9t07p_03ba_evBoxOk 2 ⟨1585, 1593, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_226 :
    m9t07p_03ba_evBoxOk 2 ⟨1593, 1601, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_227 :
    m9t07p_03ba_evBoxOk 2 ⟨1601, 1609, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_228 :
    m9t07p_03ba_evBoxOk 2 ⟨1609, 1617, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_229 :
    m9t07p_03ba_evBoxOk 2 ⟨1617, 1625, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_230 :
    m9t07p_03ba_evBoxOk 2 ⟨1625, 1633, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_231 :
    m9t07p_03ba_evBoxOk 2 ⟨1633, 1641, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_232 :
    m9t07p_03ba_evBoxOk 2 ⟨1641, 1649, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_233 :
    m9t07p_03ba_evBoxOk 2 ⟨1649, 1657, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_234 :
    m9t07p_03ba_evBoxOk 2 ⟨1657, 1665, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_235 :
    m9t07p_03ba_evBoxOk 2 ⟨1665, 1673, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_236 :
    m9t07p_03ba_evBoxOk 2 ⟨1673, 1681, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_237 :
    m9t07p_03ba_evBoxOk 2 ⟨1681, 1689, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_238 :
    m9t07p_03ba_evBoxOk 2 ⟨1689, 1697, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_239 :
    m9t07p_03ba_evBoxOk 2 ⟨1697, 1705, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_240 :
    m9t07p_03ba_evBoxOk 2 ⟨1705, 1713, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_241 :
    m9t07p_03ba_evBoxOk 2 ⟨1713, 1721, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_242 :
    m9t07p_03ba_evBoxOk 2 ⟨1721, 1729, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_243 :
    m9t07p_03ba_evBoxOk 2 ⟨1729, 1737, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_244 :
    m9t07p_03ba_evBoxOk 2 ⟨1737, 1745, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_245 :
    m9t07p_03ba_evBoxOk 2 ⟨1745, 1761, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_246 :
    m9t07p_03ba_evBoxOk 2 ⟨1761, 1777, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_247 :
    m9t07p_03ba_evBoxOk 2 ⟨1777, 1793, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_248 :
    m9t07p_03ba_evBoxOk 2 ⟨1793, 1809, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_249 :
    m9t07p_03ba_evBoxOk 2 ⟨1809, 1825, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_250 :
    m9t07p_03ba_evBoxOk 2 ⟨1825, 1841, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_251 :
    m9t07p_03ba_evBoxOk 2 ⟨1841, 1857, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_252 :
    m9t07p_03ba_evBoxOk 2 ⟨1857, 1873, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_253 :
    m9t07p_03ba_evBoxOk 2 ⟨1873, 1889, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_254 :
    m9t07p_03ba_evBoxOk 2 ⟨1889, 1905, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_255 :
    m9t07p_03ba_evBoxOk 2 ⟨1905, 1921, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_256 :
    m9t07p_03ba_evBoxOk 2 ⟨1921, 1937, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_257 :
    m9t07p_03ba_evBoxOk 2 ⟨1937, 1953, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_258 :
    m9t07p_03ba_evBoxOk 2 ⟨1953, 1969, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_259 :
    m9t07p_03ba_evBoxOk 2 ⟨1969, 1985, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_260 :
    m9t07p_03ba_evBoxOk 2 ⟨1985, 2001, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_261 :
    m9t07p_03ba_evBoxOk 2 ⟨2001, 2017, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_262 :
    m9t07p_03ba_evBoxOk 2 ⟨2017, 2033, 256, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_263 :
    m9t07p_03ba_evBoxOk 2 ⟨2033, 2041, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_264 :
    m9t07p_03ba_evBoxOk 2 ⟨2041, 2049, 256, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_265 :
    m9t07p_03ba_evBoxOk 2 ⟨2049, 2057, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_266 :
    m9t07p_03ba_evBoxOk 2 ⟨2057, 2065, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_267 :
    m9t07p_03ba_evBoxOk 2 ⟨2065, 2073, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_268 :
    m9t07p_03ba_evBoxOk 2 ⟨2073, 2081, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_269 :
    m9t07p_03ba_evBoxOk 2 ⟨2081, 2089, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_270 :
    m9t07p_03ba_evBoxOk 2 ⟨2089, 2097, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_271 :
    m9t07p_03ba_evBoxOk 2 ⟨2097, 2105, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_272 :
    m9t07p_03ba_evBoxOk 2 ⟨2105, 2113, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_273 :
    m9t07p_03ba_evBoxOk 2 ⟨2113, 2121, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_274 :
    m9t07p_03ba_evBoxOk 2 ⟨2121, 2129, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_275 :
    m9t07p_03ba_evBoxOk 2 ⟨2129, 2137, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_276 :
    m9t07p_03ba_evBoxOk 2 ⟨2137, 2145, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_277 :
    m9t07p_03ba_evBoxOk 2 ⟨2145, 2153, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_278 :
    m9t07p_03ba_evBoxOk 2 ⟨2153, 2161, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_279 :
    m9t07p_03ba_evBoxOk 2 ⟨2161, 2169, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_280 :
    m9t07p_03ba_evBoxOk 2 ⟨2169, 2177, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_281 :
    m9t07p_03ba_evBoxOk 2 ⟨2177, 2185, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_282 :
    m9t07p_03ba_evBoxOk 2 ⟨2185, 2193, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_283 :
    m9t07p_03ba_evBoxOk 2 ⟨2193, 2201, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_284 :
    m9t07p_03ba_evBoxOk 2 ⟨2201, 2209, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_285 :
    m9t07p_03ba_evBoxOk 2 ⟨2209, 2217, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_286 :
    m9t07p_03ba_evBoxOk 2 ⟨2217, 2225, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_287 :
    m9t07p_03ba_evBoxOk 2 ⟨2225, 2233, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_288 :
    m9t07p_03ba_evBoxOk 2 ⟨2233, 2241, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_289 :
    m9t07p_03ba_evBoxOk 2 ⟨2241, 2249, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_290 :
    m9t07p_03ba_evBoxOk 2 ⟨2249, 2257, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_291 :
    m9t07p_03ba_evBoxOk 2 ⟨2257, 2265, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_292 :
    m9t07p_03ba_evBoxOk 2 ⟨2265, 2273, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_293 :
    m9t07p_03ba_evBoxOk 2 ⟨2273, 2281, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_294 :
    m9t07p_03ba_evBoxOk 2 ⟨2281, 2289, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_295 :
    m9t07p_03ba_evBoxOk 2 ⟨2289, 2297, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_296 :
    m9t07p_03ba_evBoxOk 2 ⟨2297, 2305, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_297 :
    m9t07p_03ba_evBoxOk 2 ⟨2305, 2313, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_298 :
    m9t07p_03ba_evBoxOk 2 ⟨2313, 2321, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_299 :
    m9t07p_03ba_evBoxOk 2 ⟨2321, 2329, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_300 :
    m9t07p_03ba_evBoxOk 2 ⟨2329, 2337, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_301 :
    m9t07p_03ba_evBoxOk 2 ⟨2337, 2345, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_302 :
    m9t07p_03ba_evBoxOk 2 ⟨2345, 2353, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_303 :
    m9t07p_03ba_evBoxOk 2 ⟨2353, 2361, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_304 :
    m9t07p_03ba_evBoxOk 2 ⟨2361, 2369, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_305 :
    m9t07p_03ba_evBoxOk 2 ⟨2369, 2377, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_306 :
    m9t07p_03ba_evBoxOk 2 ⟨2377, 2385, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_307 :
    m9t07p_03ba_evBoxOk 2 ⟨2385, 2393, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_308 :
    m9t07p_03ba_evBoxOk 2 ⟨2393, 2401, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_309 :
    m9t07p_03ba_evBoxOk 2 ⟨2401, 2409, 256, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_310 :
    m9t07p_03ba_evBoxOk 2 ⟨2409, 2413, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_311 :
    m9t07p_03ba_evBoxOk 2 ⟨2413, 2417, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_312 :
    m9t07p_03ba_evBoxOk 2 ⟨2417, 2421, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_313 :
    m9t07p_03ba_evBoxOk 2 ⟨2421, 2425, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_314 :
    m9t07p_03ba_evBoxOk 2 ⟨2425, 2429, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_315 :
    m9t07p_03ba_evBoxOk 2 ⟨2429, 2433, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_316 :
    m9t07p_03ba_evBoxOk 2 ⟨2433, 2437, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_317 :
    m9t07p_03ba_evBoxOk 2 ⟨2437, 2441, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_318 :
    m9t07p_03ba_evBoxOk 2 ⟨2441, 2445, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_319 :
    m9t07p_03ba_evBoxOk 2 ⟨2445, 2449, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_320 :
    m9t07p_03ba_evBoxOk 2 ⟨2449, 2453, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_321 :
    m9t07p_03ba_evBoxOk 2 ⟨2453, 2457, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_322 :
    m9t07p_03ba_evBoxOk 2 ⟨2457, 2461, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_323 :
    m9t07p_03ba_evBoxOk 2 ⟨2461, 2465, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_324 :
    m9t07p_03ba_evBoxOk 2 ⟨2465, 2469, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_325 :
    m9t07p_03ba_evBoxOk 2 ⟨2469, 2473, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_326 :
    m9t07p_03ba_evBoxOk 2 ⟨2473, 2477, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_327 :
    m9t07p_03ba_evBoxOk 2 ⟨2477, 2481, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_328 :
    m9t07p_03ba_evBoxOk 2 ⟨2481, 2485, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_329 :
    m9t07p_03ba_evBoxOk 2 ⟨2485, 2489, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_330 :
    m9t07p_03ba_evBoxOk 2 ⟨2489, 2493, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_331 :
    m9t07p_03ba_evBoxOk 2 ⟨2493, 2497, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_332 :
    m9t07p_03ba_evBoxOk 2 ⟨2497, 2501, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_333 :
    m9t07p_03ba_evBoxOk 2 ⟨2501, 2505, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_334 :
    m9t07p_03ba_evBoxOk 2 ⟨2505, 2509, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_335 :
    m9t07p_03ba_evBoxOk 2 ⟨2509, 2513, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_336 :
    m9t07p_03ba_evBoxOk 2 ⟨2513, 2517, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_337 :
    m9t07p_03ba_evBoxOk 2 ⟨2517, 2521, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_338 :
    m9t07p_03ba_evBoxOk 2 ⟨2521, 2525, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_339 :
    m9t07p_03ba_evBoxOk 2 ⟨2525, 2529, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_340 :
    m9t07p_03ba_evBoxOk 2 ⟨2529, 2533, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_341 :
    m9t07p_03ba_evBoxOk 2 ⟨2533, 2537, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_342 :
    m9t07p_03ba_evBoxOk 2 ⟨2537, 2541, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_343 :
    m9t07p_03ba_evBoxOk 2 ⟨2541, 2545, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_344 :
    m9t07p_03ba_evBoxOk 2 ⟨2545, 2549, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_345 :
    m9t07p_03ba_evBoxOk 2 ⟨2549, 2553, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_346 :
    m9t07p_03ba_evBoxOk 2 ⟨2553, 2557, 256, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_347 :
    m9t07p_03ba_evBoxOk 2 ⟨2557, 2561, 256, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_348 :
    m9t07p_03ba_evBoxOk 2 ⟨2561, 2565, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_349 :
    m9t07p_03ba_evBoxOk 2 ⟨2565, 2569, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_350 :
    m9t07p_03ba_evBoxOk 2 ⟨2569, 2573, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_351 :
    m9t07p_03ba_evBoxOk 2 ⟨2573, 2577, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_352 :
    m9t07p_03ba_evBoxOk 2 ⟨2577, 2581, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_353 :
    m9t07p_03ba_evBoxOk 2 ⟨2581, 2585, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_354 :
    m9t07p_03ba_evBoxOk 2 ⟨2585, 2589, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_355 :
    m9t07p_03ba_evBoxOk 2 ⟨2589, 2593, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_356 :
    m9t07p_03ba_evBoxOk 2 ⟨2593, 2597, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_357 :
    m9t07p_03ba_evBoxOk 2 ⟨2597, 2601, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_358 :
    m9t07p_03ba_evBoxOk 2 ⟨2601, 2609, 256, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_359 :
    m9t07p_03ba_evBoxOk 2 ⟨2609, 2617, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_360 :
    m9t07p_03ba_evBoxOk 2 ⟨2617, 2625, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_361 :
    m9t07p_03ba_evBoxOk 2 ⟨2625, 2633, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_362 :
    m9t07p_03ba_evBoxOk 2 ⟨2633, 2641, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_363 :
    m9t07p_03ba_evBoxOk 2 ⟨2641, 2649, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_364 :
    m9t07p_03ba_evBoxOk 2 ⟨2649, 2657, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_365 :
    m9t07p_03ba_evBoxOk 2 ⟨2657, 2665, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_366 :
    m9t07p_03ba_evBoxOk 2 ⟨2665, 2673, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_367 :
    m9t07p_03ba_evBoxOk 2 ⟨2673, 2681, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_368 :
    m9t07p_03ba_evBoxOk 2 ⟨2681, 2689, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_369 :
    m9t07p_03ba_evBoxOk 2 ⟨2689, 2697, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_370 :
    m9t07p_03ba_evBoxOk 2 ⟨2697, 2705, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_371 :
    m9t07p_03ba_evBoxOk 2 ⟨2705, 2713, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_372 :
    m9t07p_03ba_evBoxOk 2 ⟨2713, 2721, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_373 :
    m9t07p_03ba_evBoxOk 2 ⟨2721, 2729, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_374 :
    m9t07p_03ba_evBoxOk 2 ⟨2729, 2737, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_375 :
    m9t07p_03ba_evBoxOk 2 ⟨2737, 2745, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_376 :
    m9t07p_03ba_evBoxOk 2 ⟨2745, 2753, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_377 :
    m9t07p_03ba_evBoxOk 2 ⟨2753, 2761, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_378 :
    m9t07p_03ba_evBoxOk 2 ⟨2761, 2769, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_379 :
    m9t07p_03ba_evBoxOk 2 ⟨2769, 2777, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_380 :
    m9t07p_03ba_evBoxOk 2 ⟨2777, 2785, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_381 :
    m9t07p_03ba_evBoxOk 2 ⟨2785, 2793, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_382 :
    m9t07p_03ba_evBoxOk 2 ⟨2793, 2801, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_383 :
    m9t07p_03ba_evBoxOk 2 ⟨2801, 2817, 256, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_384 :
    m9t07p_03ba_evBoxOk 2 ⟨2817, 2833, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_385 :
    m9t07p_03ba_evBoxOk 2 ⟨2833, 2849, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_386 :
    m9t07p_03ba_evBoxOk 2 ⟨2849, 2865, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_387 :
    m9t07p_03ba_evBoxOk 2 ⟨2865, 2881, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_388 :
    m9t07p_03ba_evBoxOk 2 ⟨2881, 2897, 256, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_389 :
    m9t07p_03ba_evBoxOk 2 ⟨2897, 2913, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_390 :
    m9t07p_03ba_evBoxOk 2 ⟨2913, 2929, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_391 :
    m9t07p_03ba_evBoxOk 2 ⟨2929, 2945, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_392 :
    m9t07p_03ba_evBoxOk 2 ⟨2945, 2961, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_393 :
    m9t07p_03ba_evBoxOk 2 ⟨2961, 2977, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_394 :
    m9t07p_03ba_evBoxOk 2 ⟨2977, 2993, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_395 :
    m9t07p_03ba_evBoxOk 2 ⟨2993, 3009, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_396 :
    m9t07p_03ba_evBoxOk 2 ⟨3009, 3025, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_397 :
    m9t07p_03ba_evBoxOk 2 ⟨3025, 3041, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_398 :
    m9t07p_03ba_evBoxOk 2 ⟨3041, 3057, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_399 :
    m9t07p_03ba_evBoxOk 2 ⟨3057, 3073, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_400 :
    m9t07p_03ba_evBoxOk 2 ⟨3073, 3089, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_401 :
    m9t07p_03ba_evBoxOk 2 ⟨3089, 3105, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_402 :
    m9t07p_03ba_evBoxOk 2 ⟨3105, 3137, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_403 :
    m9t07p_03ba_evBoxOk 2 ⟨3137, 3169, 256, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_404 :
    m9t07p_03ba_evBoxOk 2 ⟨3169, 3201, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_405 :
    m9t07p_03ba_evBoxOk 2 ⟨3201, 3233, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_406 :
    m9t07p_03ba_evBoxOk 2 ⟨3233, 3265, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_407 :
    m9t07p_03ba_evBoxOk 2 ⟨3265, 3297, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_408 :
    m9t07p_03ba_evBoxOk 2 ⟨3297, 3329, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_409 :
    m9t07p_03ba_evBoxOk 2 ⟨3329, 3361, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_410 :
    m9t07p_03ba_evBoxOk 2 ⟨3361, 3393, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_411 :
    m9t07p_03ba_evBoxOk 2 ⟨3393, 3425, 256, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_412 :
    m9t07p_03ba_evBoxOk 2 ⟨3425, 3457, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_413 :
    m9t07p_03ba_evBoxOk 2 ⟨3457, 3489, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_414 :
    m9t07p_03ba_evBoxOk 2 ⟨3489, 3521, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_415 :
    m9t07p_03ba_evBoxOk 2 ⟨3521, 3553, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_416 :
    m9t07p_03ba_evBoxOk 2 ⟨3553, 3585, 256, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_417 :
    m9t07p_03ba_evBoxOk 2 ⟨3585, 3617, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_418 :
    m9t07p_03ba_evBoxOk 2 ⟨3617, 3681, 256, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_419 :
    m9t07p_03ba_evBoxOk 2 ⟨3681, 3745, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_420 :
    m9t07p_03ba_evBoxOk 2 ⟨3745, 3809, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_421 :
    m9t07p_03ba_evBoxOk 2 ⟨3809, 3873, 256, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_422 :
    m9t07p_03ba_evBoxOk 2 ⟨3873, 3937, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_423 :
    m9t07p_03ba_evBoxOk 2 ⟨3937, 4001, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_424 :
    m9t07p_03ba_evBoxOk 2 ⟨4001, 4065, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_425 :
    m9t07p_03ba_evBoxOk 2 ⟨4065, 4129, 256, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_426 :
    m9t07p_03ba_evBoxOk 2 ⟨4129, 4193, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_427 :
    m9t07p_03ba_evBoxOk 2 ⟨4193, 4257, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_428 :
    m9t07p_03ba_evBoxOk 2 ⟨4257, 4321, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_429 :
    m9t07p_03ba_evBoxOk 2 ⟨4321, 4385, 256, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_430 :
    m9t07p_03ba_evBoxOk 2 ⟨4385, 4449, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_431 :
    m9t07p_03ba_evBoxOk 2 ⟨4449, 4513, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_432 :
    m9t07p_03ba_evBoxOk 2 ⟨4513, 4641, 256, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_433 :
    m9t07p_03ba_evBoxOk 2 ⟨4641, 4769, 256, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_434 :
    m9t07p_03ba_evBoxOk 2 ⟨4769, 4897, 256, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_435 :
    m9t07p_03ba_evBoxOk 2 ⟨4897, 5025, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_436 :
    m9t07p_03ba_evBoxOk 2 ⟨5025, 5153, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_437 :
    m9t07p_03ba_evBoxOk 2 ⟨5153, 5281, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_438 :
    m9t07p_03ba_evBoxOk 2 ⟨5281, 5409, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_439 :
    m9t07p_03ba_evBoxOk 2 ⟨5409, 5537, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_440 :
    m9t07p_03ba_evBoxOk 2 ⟨5537, 5665, 256, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_441 :
    m9t07p_03ba_evBoxOk 2 ⟨5665, 5793, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_442 :
    m9t07p_03ba_evBoxOk 2 ⟨5793, 5921, 256, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_443 :
    m9t07p_03ba_evBoxOk 2 ⟨5921, 6177, 256, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_444 :
    m9t07p_03ba_evBoxOk 2 ⟨6177, 6433, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_445 :
    m9t07p_03ba_evBoxOk 2 ⟨6433, 6689, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_446 :
    m9t07p_03ba_evBoxOk 2 ⟨6689, 6945, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_447 :
    m9t07p_03ba_evBoxOk 2 ⟨6945, 7201, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_448 :
    m9t07p_03ba_evBoxOk 2 ⟨7201, 7457, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_449 :
    m9t07p_03ba_evBoxOk 2 ⟨7457, 7713, 256, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_450 :
    m9t07p_03ba_evBoxOk 2 ⟨7713, 7969, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_451 :
    m9t07p_03ba_evBoxOk 2 ⟨7969, 8225, 256, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_452 :
    m9t07p_03ba_evBoxOk 2 ⟨8225, 8481, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_453 :
    m9t07p_03ba_evBoxOk 2 ⟨8481, 8737, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_454 :
    m9t07p_03ba_evBoxOk 2 ⟨8737, 8993, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_455 :
    m9t07p_03ba_evBoxOk 2 ⟨8993, 9249, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_456 :
    m9t07p_03ba_evBoxOk 2 ⟨9249, 9505, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_457 :
    m9t07p_03ba_evBoxOk 2 ⟨9505, 9761, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_458 :
    m9t07p_03ba_evBoxOk 2 ⟨9761, 10273, 256, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_459 :
    m9t07p_03ba_evBoxOk 2 ⟨10273, 10785, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_460 :
    m9t07p_03ba_evBoxOk 2 ⟨10785, 11297, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_461 :
    m9t07p_03ba_evBoxOk 2 ⟨22594, 23585, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_462 :
    m9t07p_03ba_evBoxOk 2 ⟨23585, 24576, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t07p_03ba_ev2_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03ba_m11 m9t07p_03ba_m12 m9t07p_03ba_m22
      m9t07p_03ba_m11Col m9t07p_03ba_m12Col m9t07p_03ba_m22Col
      m9t07p_03ba_hsI m9t07p_03ba_hσI m9t07p_03ba_heI
      2 48 1
      551 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03ba_m11 m9t07p_03ba_m12 m9t07p_03ba_m22
      m9t07p_03ba_m11Col m9t07p_03ba_m12Col m9t07p_03ba_m22Col
      m9t07p_03ba_hsI m9t07p_03ba_hσI m9t07p_03ba_heI
      2 48 1
      3 1 (m9t07p_03ba_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_59 <|
  hr
private theorem m9t07p_03ba_ev2_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03ba_m11 m9t07p_03ba_m12 m9t07p_03ba_m22
      m9t07p_03ba_m11Col m9t07p_03ba_m12Col m9t07p_03ba_m22Col
      m9t07p_03ba_hsI m9t07p_03ba_hσI m9t07p_03ba_heI
      2 48 1
      320 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03ba_m11 m9t07p_03ba_m12 m9t07p_03ba_m22
      m9t07p_03ba_m11Col m9t07p_03ba_m12Col m9t07p_03ba_m22Col
      m9t07p_03ba_hsI m9t07p_03ba_hσI m9t07p_03ba_heI
      2 48 1
      551 128 (m9t07p_03ba_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_119 <|
  hr
private theorem m9t07p_03ba_ev2_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03ba_m11 m9t07p_03ba_m12 m9t07p_03ba_m22
      m9t07p_03ba_m11Col m9t07p_03ba_m12Col m9t07p_03ba_m22Col
      m9t07p_03ba_hsI m9t07p_03ba_hσI m9t07p_03ba_heI
      2 48 1
      1455 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03ba_m11 m9t07p_03ba_m12 m9t07p_03ba_m22
      m9t07p_03ba_m11Col m9t07p_03ba_m12Col m9t07p_03ba_m22Col
      m9t07p_03ba_hsI m9t07p_03ba_hσI m9t07p_03ba_heI
      2 48 1
      320 64 (m9t07p_03ba_ev2_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_179 <|
  hr
private theorem m9t07p_03ba_ev2_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03ba_m11 m9t07p_03ba_m12 m9t07p_03ba_m22
      m9t07p_03ba_m11Col m9t07p_03ba_m12Col m9t07p_03ba_m22Col
      m9t07p_03ba_hsI m9t07p_03ba_hσI m9t07p_03ba_heI
      2 48 1
      1705 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03ba_m11 m9t07p_03ba_m12 m9t07p_03ba_m22
      m9t07p_03ba_m11Col m9t07p_03ba_m12Col m9t07p_03ba_m22Col
      m9t07p_03ba_hsI m9t07p_03ba_hσI m9t07p_03ba_heI
      2 48 1
      1455 256 (m9t07p_03ba_ev2_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_239 <|
  hr
private theorem m9t07p_03ba_ev2_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03ba_m11 m9t07p_03ba_m12 m9t07p_03ba_m22
      m9t07p_03ba_m11Col m9t07p_03ba_m12Col m9t07p_03ba_m22Col
      m9t07p_03ba_hsI m9t07p_03ba_hσI m9t07p_03ba_heI
      2 48 1
      2329 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03ba_m11 m9t07p_03ba_m12 m9t07p_03ba_m22
      m9t07p_03ba_m11Col m9t07p_03ba_m12Col m9t07p_03ba_m22Col
      m9t07p_03ba_hsI m9t07p_03ba_hσI m9t07p_03ba_heI
      2 48 1
      1705 256 (m9t07p_03ba_ev2_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_299 <|
  hr
private theorem m9t07p_03ba_ev2_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03ba_m11 m9t07p_03ba_m12 m9t07p_03ba_m22
      m9t07p_03ba_m11Col m9t07p_03ba_m12Col m9t07p_03ba_m22Col
      m9t07p_03ba_hsI m9t07p_03ba_hσI m9t07p_03ba_heI
      2 48 1
      2617 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03ba_m11 m9t07p_03ba_m12 m9t07p_03ba_m22
      m9t07p_03ba_m11Col m9t07p_03ba_m12Col m9t07p_03ba_m22Col
      m9t07p_03ba_hsI m9t07p_03ba_hσI m9t07p_03ba_heI
      2 48 1
      2329 256 (m9t07p_03ba_ev2_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_359 <|
  hr
private theorem m9t07p_03ba_ev2_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03ba_m11 m9t07p_03ba_m12 m9t07p_03ba_m22
      m9t07p_03ba_m11Col m9t07p_03ba_m12Col m9t07p_03ba_m22Col
      m9t07p_03ba_hsI m9t07p_03ba_hσI m9t07p_03ba_heI
      2 48 1
      3745 256 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03ba_m11 m9t07p_03ba_m12 m9t07p_03ba_m22
      m9t07p_03ba_m11Col m9t07p_03ba_m12Col m9t07p_03ba_m22Col
      m9t07p_03ba_hsI m9t07p_03ba_hσI m9t07p_03ba_heI
      2 48 1
      2617 256 (m9t07p_03ba_ev2_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_419 <|
  hr
private theorem m9t07p_03ba_ev2_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03ba_m11 m9t07p_03ba_m12 m9t07p_03ba_m22
      m9t07p_03ba_m11Col m9t07p_03ba_m12Col m9t07p_03ba_m22Col
      m9t07p_03ba_hsI m9t07p_03ba_hσI m9t07p_03ba_heI
      2 48 1
      3745 256 m9t07p_03ba_ev2_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t07p_03ba_ev2_462 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t07p_03ba_ev2_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03ba_m11 m9t07p_03ba_m12 m9t07p_03ba_m22
      m9t07p_03ba_m11Col m9t07p_03ba_m12Col m9t07p_03ba_m22Col
      m9t07p_03ba_hsI m9t07p_03ba_hσI m9t07p_03ba_heI
      2 48 1
      3 1 m9t07p_03ba_ev2_boxes = true :=
  m9t07p_03ba_ev2_ok_s0 <|
  m9t07p_03ba_ev2_ok_s1 <|
  m9t07p_03ba_ev2_ok_s2 <|
  m9t07p_03ba_ev2_ok_s3 <|
  m9t07p_03ba_ev2_ok_s4 <|
  m9t07p_03ba_ev2_ok_s5 <|
  m9t07p_03ba_ev2_ok_s6 <|
  m9t07p_03ba_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
