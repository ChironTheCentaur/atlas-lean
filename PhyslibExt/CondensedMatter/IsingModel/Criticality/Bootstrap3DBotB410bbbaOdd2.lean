/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbaCore

/-!
# Mixed Odd Chunk 2 for `[0.5177,0.51805]x[1.37375,1.375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b4_10bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbba_od2_0 :
    b4_10bbba_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_1 :
    b4_10bbba_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_2 :
    b4_10bbba_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_3 :
    b4_10bbba_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_4 :
    b4_10bbba_odBoxOk 2
      ⟨53, 54, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_5 :
    b4_10bbba_odBoxOk 2
      ⟨108, 109, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_6 :
    b4_10bbba_odBoxOk 2
      ⟨109, 110, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_7 :
    b4_10bbba_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_8 :
    b4_10bbba_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_9 :
    b4_10bbba_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_10 :
    b4_10bbba_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_11 :
    b4_10bbba_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_12 :
    b4_10bbba_odBoxOk 2
      ⟨227, 228, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_13 :
    b4_10bbba_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_14 :
    b4_10bbba_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_15 :
    b4_10bbba_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_16 :
    b4_10bbba_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_17 :
    b4_10bbba_odBoxOk 2
      ⟨232, 233, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_18 :
    b4_10bbba_odBoxOk 2
      ⟨233, 234, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_19 :
    b4_10bbba_odBoxOk 2
      ⟨234, 235, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_20 :
    b4_10bbba_odBoxOk 2
      ⟨235, 236, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_21 :
    b4_10bbba_odBoxOk 2
      ⟨236, 237, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_22 :
    b4_10bbba_odBoxOk 2
      ⟨474, 475, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_23 :
    b4_10bbba_odBoxOk 2
      ⟨475, 476, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_24 :
    b4_10bbba_odBoxOk 2
      ⟨476, 477, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_25 :
    b4_10bbba_odBoxOk 2
      ⟨477, 478, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_26 :
    b4_10bbba_odBoxOk 2
      ⟨478, 479, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_27 :
    b4_10bbba_odBoxOk 2
      ⟨479, 480, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_28 :
    b4_10bbba_odBoxOk 2
      ⟨480, 481, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_29 :
    b4_10bbba_odBoxOk 2
      ⟨481, 482, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_30 :
    b4_10bbba_odBoxOk 2
      ⟨482, 483, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_31 :
    b4_10bbba_odBoxOk 2
      ⟨483, 484, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_32 :
    b4_10bbba_odBoxOk 2
      ⟨242, 243, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_33 :
    b4_10bbba_odBoxOk 2
      ⟨243, 244, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_34 :
    b4_10bbba_odBoxOk 2
      ⟨244, 245, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_35 :
    b4_10bbba_odBoxOk 2
      ⟨245, 246, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_36 :
    b4_10bbba_odBoxOk 2
      ⟨246, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_37 :
    b4_10bbba_odBoxOk 2
      ⟨247, 248, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_38 :
    b4_10bbba_odBoxOk 2
      ⟨248, 249, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_39 :
    b4_10bbba_odBoxOk 2
      ⟨249, 250, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_40 :
    b4_10bbba_odBoxOk 2
      ⟨250, 251, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_41 :
    b4_10bbba_odBoxOk 2
      ⟨251, 252, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_42 :
    b4_10bbba_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_43 :
    b4_10bbba_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_44 :
    b4_10bbba_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_45 :
    b4_10bbba_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_46 :
    b4_10bbba_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_47 :
    b4_10bbba_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_48 :
    b4_10bbba_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_49 :
    b4_10bbba_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_50 :
    b4_10bbba_odBoxOk 2
      ⟨260, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_51 :
    b4_10bbba_odBoxOk 2
      ⟨261, 262, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_52 :
    b4_10bbba_odBoxOk 2
      ⟨262, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_53 :
    b4_10bbba_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_54 :
    b4_10bbba_odBoxOk 2
      ⟨264, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_55 :
    b4_10bbba_odBoxOk 2
      ⟨265, 266, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_56 :
    b4_10bbba_odBoxOk 2
      ⟨266, 267, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_57 :
    b4_10bbba_odBoxOk 2
      ⟨267, 268, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_58 :
    b4_10bbba_odBoxOk 2
      ⟨268, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_59 :
    b4_10bbba_odBoxOk 2
      ⟨269, 270, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_60 :
    b4_10bbba_odBoxOk 2
      ⟨270, 271, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_61 :
    b4_10bbba_odBoxOk 2
      ⟨271, 272, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_62 :
    b4_10bbba_odBoxOk 2
      ⟨272, 273, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_63 :
    b4_10bbba_odBoxOk 2
      ⟨273, 274, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_64 :
    b4_10bbba_odBoxOk 2
      ⟨548, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_65 :
    b4_10bbba_odBoxOk 2
      ⟨549, 550, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_66 :
    b4_10bbba_odBoxOk 2
      ⟨550, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_67 :
    b4_10bbba_odBoxOk 2
      ⟨551, 552, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_68 :
    b4_10bbba_odBoxOk 2
      ⟨552, 553, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_69 :
    b4_10bbba_odBoxOk 2
      ⟨553, 554, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_70 :
    b4_10bbba_odBoxOk 2
      ⟨554, 555, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_71 :
    b4_10bbba_odBoxOk 2
      ⟨555, 556, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_72 :
    b4_10bbba_odBoxOk 2
      ⟨556, 557, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_73 :
    b4_10bbba_odBoxOk 2
      ⟨557, 558, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_74 :
    b4_10bbba_odBoxOk 2
      ⟨558, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_75 :
    b4_10bbba_odBoxOk 2
      ⟨559, 560, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_76 :
    b4_10bbba_odBoxOk 2
      ⟨560, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_77 :
    b4_10bbba_odBoxOk 2
      ⟨561, 562, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_78 :
    b4_10bbba_odBoxOk 2
      ⟨562, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_79 :
    b4_10bbba_odBoxOk 2
      ⟨563, 564, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_80 :
    b4_10bbba_odBoxOk 2
      ⟨564, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_81 :
    b4_10bbba_odBoxOk 2
      ⟨565, 566, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_82 :
    b4_10bbba_odBoxOk 2
      ⟨566, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_83 :
    b4_10bbba_odBoxOk 2
      ⟨567, 568, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_84 :
    b4_10bbba_odBoxOk 2
      ⟨568, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_85 :
    b4_10bbba_odBoxOk 2
      ⟨569, 570, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_86 :
    b4_10bbba_odBoxOk 2
      ⟨570, 571, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_87 :
    b4_10bbba_odBoxOk 2
      ⟨571, 572, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_88 :
    b4_10bbba_odBoxOk 2
      ⟨286, 287, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_89 :
    b4_10bbba_odBoxOk 2
      ⟨287, 288, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_90 :
    b4_10bbba_odBoxOk 2
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_91 :
    b4_10bbba_odBoxOk 2
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_92 :
    b4_10bbba_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_93 :
    b4_10bbba_odBoxOk 2
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_94 :
    b4_10bbba_odBoxOk 2
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_95 :
    b4_10bbba_odBoxOk 2
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_96 :
    b4_10bbba_odBoxOk 2
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_97 :
    b4_10bbba_odBoxOk 2
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_98 :
    b4_10bbba_odBoxOk 2
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_99 :
    b4_10bbba_odBoxOk 2
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_100 :
    b4_10bbba_odBoxOk 2
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_101 :
    b4_10bbba_odBoxOk 2
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_102 :
    b4_10bbba_odBoxOk 2
      ⟨300, 301, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_103 :
    b4_10bbba_odBoxOk 2
      ⟨301, 302, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_104 :
    b4_10bbba_odBoxOk 2
      ⟨302, 303, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_105 :
    b4_10bbba_odBoxOk 2
      ⟨303, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_106 :
    b4_10bbba_odBoxOk 2
      ⟨305, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_107 :
    b4_10bbba_odBoxOk 2
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_108 :
    b4_10bbba_odBoxOk 2
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_109 :
    b4_10bbba_odBoxOk 2
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_110 :
    b4_10bbba_odBoxOk 2
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_111 :
    b4_10bbba_odBoxOk 2
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_112 :
    b4_10bbba_odBoxOk 2
      ⟨317, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_113 :
    b4_10bbba_odBoxOk 2
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_114 :
    b4_10bbba_odBoxOk 2
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_115 :
    b4_10bbba_odBoxOk 2
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_116 :
    b4_10bbba_odBoxOk 2
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_117 :
    b4_10bbba_odBoxOk 2
      ⟨327, 329, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_118 :
    b4_10bbba_odBoxOk 2
      ⟨329, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_119 :
    b4_10bbba_odBoxOk 2
      ⟨331, 333, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_120 :
    b4_10bbba_odBoxOk 2
      ⟨333, 335, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_121 :
    b4_10bbba_odBoxOk 2
      ⟨335, 337, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_122 :
    b4_10bbba_odBoxOk 2
      ⟨337, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_123 :
    b4_10bbba_odBoxOk 2
      ⟨339, 341, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_124 :
    b4_10bbba_odBoxOk 2
      ⟨341, 343, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_125 :
    b4_10bbba_odBoxOk 2
      ⟨343, 345, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_126 :
    b4_10bbba_odBoxOk 2
      ⟨345, 349, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_127 :
    b4_10bbba_odBoxOk 2
      ⟨349, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_128 :
    b4_10bbba_odBoxOk 2
      ⟨353, 357, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_129 :
    b4_10bbba_odBoxOk 2
      ⟨357, 361, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_130 :
    b4_10bbba_odBoxOk 2
      ⟨361, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_131 :
    b4_10bbba_odBoxOk 2
      ⟨365, 369, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_132 :
    b4_10bbba_odBoxOk 2
      ⟨369, 373, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_133 :
    b4_10bbba_odBoxOk 2
      ⟨373, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_134 :
    b4_10bbba_odBoxOk 2
      ⟨377, 381, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_135 :
    b4_10bbba_odBoxOk 2
      ⟨381, 385, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_136 :
    b4_10bbba_odBoxOk 2
      ⟨385, 389, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_137 :
    b4_10bbba_odBoxOk 2
      ⟨389, 393, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_138 :
    b4_10bbba_odBoxOk 2
      ⟨393, 397, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_139 :
    b4_10bbba_odBoxOk 2
      ⟨397, 401, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_140 :
    b4_10bbba_odBoxOk 2
      ⟨401, 405, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_141 :
    b4_10bbba_odBoxOk 2
      ⟨405, 409, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_142 :
    b4_10bbba_odBoxOk 2
      ⟨409, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_143 :
    b4_10bbba_odBoxOk 2
      ⟨413, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_144 :
    b4_10bbba_odBoxOk 2
      ⟨417, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_145 :
    b4_10bbba_odBoxOk 2
      ⟨421, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_146 :
    b4_10bbba_odBoxOk 2
      ⟨425, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_147 :
    b4_10bbba_odBoxOk 2
      ⟨429, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_148 :
    b4_10bbba_odBoxOk 2
      ⟨433, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_149 :
    b4_10bbba_odBoxOk 2
      ⟨437, 441, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_150 :
    b4_10bbba_odBoxOk 2
      ⟨441, 445, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_151 :
    b4_10bbba_odBoxOk 2
      ⟨445, 449, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_152 :
    b4_10bbba_odBoxOk 2
      ⟨449, 453, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_153 :
    b4_10bbba_odBoxOk 2
      ⟨453, 457, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_154 :
    b4_10bbba_odBoxOk 2
      ⟨457, 461, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_155 :
    b4_10bbba_odBoxOk 2
      ⟨461, 465, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_156 :
    b4_10bbba_odBoxOk 2
      ⟨465, 469, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_157 :
    b4_10bbba_odBoxOk 2
      ⟨469, 473, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_158 :
    b4_10bbba_odBoxOk 2
      ⟨473, 477, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_159 :
    b4_10bbba_odBoxOk 2
      ⟨477, 481, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_160 :
    b4_10bbba_odBoxOk 2
      ⟨481, 485, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_161 :
    b4_10bbba_odBoxOk 2
      ⟨485, 489, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_162 :
    b4_10bbba_odBoxOk 2
      ⟨489, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_163 :
    b4_10bbba_odBoxOk 2
      ⟨493, 497, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_164 :
    b4_10bbba_odBoxOk 2
      ⟨497, 501, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_165 :
    b4_10bbba_odBoxOk 2
      ⟨501, 505, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_166 :
    b4_10bbba_odBoxOk 2
      ⟨505, 509, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_167 :
    b4_10bbba_odBoxOk 2
      ⟨509, 513, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_168 :
    b4_10bbba_odBoxOk 2
      ⟨513, 517, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_169 :
    b4_10bbba_odBoxOk 2
      ⟨517, 521, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_170 :
    b4_10bbba_odBoxOk 2
      ⟨521, 525, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_171 :
    b4_10bbba_odBoxOk 2
      ⟨525, 529, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_172 :
    b4_10bbba_odBoxOk 2
      ⟨529, 533, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_173 :
    b4_10bbba_odBoxOk 2
      ⟨533, 537, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_174 :
    b4_10bbba_odBoxOk 2
      ⟨537, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_175 :
    b4_10bbba_odBoxOk 2
      ⟨541, 545, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_176 :
    b4_10bbba_odBoxOk 2
      ⟨545, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_177 :
    b4_10bbba_odBoxOk 2
      ⟨549, 553, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_178 :
    b4_10bbba_odBoxOk 2
      ⟨553, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_179 :
    b4_10bbba_odBoxOk 2
      ⟨557, 561, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_180 :
    b4_10bbba_odBoxOk 2
      ⟨561, 565, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_181 :
    b4_10bbba_odBoxOk 2
      ⟨565, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_182 :
    b4_10bbba_odBoxOk 2
      ⟨569, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_183 :
    b4_10bbba_odBoxOk 2
      ⟨573, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_184 :
    b4_10bbba_odBoxOk 2
      ⟨577, 585, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_185 :
    b4_10bbba_odBoxOk 2
      ⟨585, 593, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_186 :
    b4_10bbba_odBoxOk 2
      ⟨593, 601, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_187 :
    b4_10bbba_odBoxOk 2
      ⟨601, 609, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_188 :
    b4_10bbba_odBoxOk 2
      ⟨609, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_189 :
    b4_10bbba_odBoxOk 2
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_190 :
    b4_10bbba_odBoxOk 2
      ⟨625, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_191 :
    b4_10bbba_odBoxOk 2
      ⟨633, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_192 :
    b4_10bbba_odBoxOk 2
      ⟨641, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_193 :
    b4_10bbba_odBoxOk 2
      ⟨649, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_194 :
    b4_10bbba_odBoxOk 2
      ⟨657, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_195 :
    b4_10bbba_odBoxOk 2
      ⟨665, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_196 :
    b4_10bbba_odBoxOk 2
      ⟨673, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_197 :
    b4_10bbba_odBoxOk 2
      ⟨681, 689, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_198 :
    b4_10bbba_odBoxOk 2
      ⟨689, 697, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_199 :
    b4_10bbba_odBoxOk 2
      ⟨697, 705, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_200 :
    b4_10bbba_odBoxOk 2
      ⟨705, 713, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_201 :
    b4_10bbba_odBoxOk 2
      ⟨713, 721, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_202 :
    b4_10bbba_odBoxOk 2
      ⟨721, 729, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_203 :
    b4_10bbba_odBoxOk 2
      ⟨729, 737, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_204 :
    b4_10bbba_odBoxOk 2
      ⟨737, 745, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_205 :
    b4_10bbba_odBoxOk 2
      ⟨745, 761, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_206 :
    b4_10bbba_odBoxOk 2
      ⟨761, 777, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_207 :
    b4_10bbba_odBoxOk 2
      ⟨777, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_208 :
    b4_10bbba_odBoxOk 2
      ⟨793, 809, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_209 :
    b4_10bbba_odBoxOk 2
      ⟨809, 825, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_210 :
    b4_10bbba_odBoxOk 2
      ⟨825, 841, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_211 :
    b4_10bbba_odBoxOk 2
      ⟨841, 857, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_212 :
    b4_10bbba_odBoxOk 2
      ⟨857, 873, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_213 :
    b4_10bbba_odBoxOk 2
      ⟨873, 889, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_214 :
    b4_10bbba_odBoxOk 2
      ⟨889, 905, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_215 :
    b4_10bbba_odBoxOk 2
      ⟨905, 921, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_216 :
    b4_10bbba_odBoxOk 2
      ⟨921, 937, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_217 :
    b4_10bbba_odBoxOk 2
      ⟨937, 953, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_218 :
    b4_10bbba_odBoxOk 2
      ⟨953, 969, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_219 :
    b4_10bbba_odBoxOk 2
      ⟨969, 985, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_220 :
    b4_10bbba_odBoxOk 2
      ⟨985, 1001, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_221 :
    b4_10bbba_odBoxOk 2
      ⟨1001, 1017, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_222 :
    b4_10bbba_odBoxOk 2
      ⟨1017, 1049, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_223 :
    b4_10bbba_odBoxOk 2
      ⟨1049, 1081, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_224 :
    b4_10bbba_odBoxOk 2
      ⟨1081, 1113, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_225 :
    b4_10bbba_odBoxOk 2
      ⟨1113, 1145, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_226 :
    b4_10bbba_odBoxOk 2
      ⟨1145, 1177, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_227 :
    b4_10bbba_odBoxOk 2
      ⟨1177, 1209, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_228 :
    b4_10bbba_odBoxOk 2
      ⟨1209, 1241, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_229 :
    b4_10bbba_odBoxOk 2
      ⟨1241, 1273, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_230 :
    b4_10bbba_odBoxOk 2
      ⟨1273, 1305, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_231 :
    b4_10bbba_odBoxOk 2
      ⟨1305, 1337, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_232 :
    b4_10bbba_odBoxOk 2
      ⟨1337, 1369, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_233 :
    b4_10bbba_odBoxOk 2
      ⟨1369, 1401, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_234 :
    b4_10bbba_odBoxOk 2
      ⟨1401, 1433, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_235 :
    b4_10bbba_odBoxOk 2
      ⟨1433, 1465, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_236 :
    b4_10bbba_odBoxOk 2
      ⟨1465, 1497, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_237 :
    b4_10bbba_odBoxOk 2
      ⟨1497, 1561, 64, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_238 :
    b4_10bbba_odBoxOk 2
      ⟨1561, 1625, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_239 :
    b4_10bbba_odBoxOk 2
      ⟨1625, 1689, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_240 :
    b4_10bbba_odBoxOk 2
      ⟨1689, 1753, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_241 :
    b4_10bbba_odBoxOk 2
      ⟨1753, 1817, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_242 :
    b4_10bbba_odBoxOk 2
      ⟨1817, 1881, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_243 :
    b4_10bbba_odBoxOk 2
      ⟨1881, 1945, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_244 :
    b4_10bbba_odBoxOk 2
      ⟨1945, 2009, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_245 :
    b4_10bbba_odBoxOk 2
      ⟨2009, 2073, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_246 :
    b4_10bbba_odBoxOk 2
      ⟨2073, 2137, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_247 :
    b4_10bbba_odBoxOk 2
      ⟨2137, 2201, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_248 :
    b4_10bbba_odBoxOk 2
      ⟨2201, 2265, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_249 :
    b4_10bbba_odBoxOk 2
      ⟨2265, 2329, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_250 :
    b4_10bbba_odBoxOk 2
      ⟨2329, 2393, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_251 :
    b4_10bbba_odBoxOk 2
      ⟨2393, 2457, 64, 11, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_252 :
    b4_10bbba_odBoxOk 2
      ⟨2457, 2585, 64, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_253 :
    b4_10bbba_odBoxOk 2
      ⟨2585, 2713, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_254 :
    b4_10bbba_odBoxOk 2
      ⟨2713, 2841, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_255 :
    b4_10bbba_odBoxOk 2
      ⟨5682, 5913, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_256 :
    b4_10bbba_odBoxOk 2
      ⟨5913, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_pPos b4_10bbba_pNeg b4_10bbba_pPosCol b4_10bbba_pNegCol
      10354 10361 27475 27500 20000 2
      48 1
      270 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_pPos b4_10bbba_pNeg b4_10bbba_pPosCol b4_10bbba_pNegCol
      10354 10361 27475 27500 20000 2
      48 1
      3 1 (b4_10bbba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_59 <|
  hr
private theorem b4_10bbba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_pPos b4_10bbba_pNeg b4_10bbba_pPosCol b4_10bbba_pNegCol
      10354 10361 27475 27500 20000 2
      48 1
      333 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_pPos b4_10bbba_pNeg b4_10bbba_pPosCol b4_10bbba_pNegCol
      10354 10361 27475 27500 20000 2
      48 1
      270 64 (b4_10bbba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_119 <|
  hr
private theorem b4_10bbba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_pPos b4_10bbba_pNeg b4_10bbba_pPosCol b4_10bbba_pNegCol
      10354 10361 27475 27500 20000 2
      48 1
      561 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_pPos b4_10bbba_pNeg b4_10bbba_pPosCol b4_10bbba_pNegCol
      10354 10361 27475 27500 20000 2
      48 1
      333 64 (b4_10bbba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_179 <|
  hr
private theorem b4_10bbba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_pPos b4_10bbba_pNeg b4_10bbba_pPosCol b4_10bbba_pNegCol
      10354 10361 27475 27500 20000 2
      48 1
      1689 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_pPos b4_10bbba_pNeg b4_10bbba_pPosCol b4_10bbba_pNegCol
      10354 10361 27475 27500 20000 2
      48 1
      561 64 (b4_10bbba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_239 <|
  hr
private theorem b4_10bbba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_pPos b4_10bbba_pNeg b4_10bbba_pPosCol b4_10bbba_pNegCol
      10354 10361 27475 27500 20000 2
      48 1
      1689 64 b4_10bbba_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbba_od2_256 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10bbba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbba_pPos b4_10bbba_pNeg b4_10bbba_pPosCol b4_10bbba_pNegCol
      10354 10361 27475 27500 20000 2
      48 1
      3 1 b4_10bbba_od2_boxes = true :=
  b4_10bbba_od2_ok_s0 <|
  b4_10bbba_od2_ok_s1 <|
  b4_10bbba_od2_ok_s2 <|
  b4_10bbba_od2_ok_s3 <|
  b4_10bbba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
