/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1204bbbCore

/-!
# Mixed Odd Chunk 2 for `[0.51675,0.517]x[1.40625,1.4065]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9t12_04bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_04bbb_od2_0 :
    m9t12_04bbb_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_1 :
    m9t12_04bbb_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_2 :
    m9t12_04bbb_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_3 :
    m9t12_04bbb_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_4 :
    m9t12_04bbb_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_5 :
    m9t12_04bbb_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_6 :
    m9t12_04bbb_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_7 :
    m9t12_04bbb_odBoxOk 2
      ⟨55, 56, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_8 :
    m9t12_04bbb_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_9 :
    m9t12_04bbb_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_10 :
    m9t12_04bbb_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_11 :
    m9t12_04bbb_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_12 :
    m9t12_04bbb_odBoxOk 2
      ⟨116, 117, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_13 :
    m9t12_04bbb_odBoxOk 2
      ⟨117, 118, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_14 :
    m9t12_04bbb_odBoxOk 2
      ⟨118, 119, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_15 :
    m9t12_04bbb_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_16 :
    m9t12_04bbb_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_17 :
    m9t12_04bbb_odBoxOk 2
      ⟨121, 122, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_18 :
    m9t12_04bbb_odBoxOk 2
      ⟨122, 123, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_19 :
    m9t12_04bbb_odBoxOk 2
      ⟨123, 124, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_20 :
    m9t12_04bbb_odBoxOk 2
      ⟨248, 249, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_21 :
    m9t12_04bbb_odBoxOk 2
      ⟨249, 250, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_22 :
    m9t12_04bbb_odBoxOk 2
      ⟨250, 251, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_23 :
    m9t12_04bbb_odBoxOk 2
      ⟨251, 252, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_24 :
    m9t12_04bbb_odBoxOk 2
      ⟨252, 253, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_25 :
    m9t12_04bbb_odBoxOk 2
      ⟨253, 254, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_26 :
    m9t12_04bbb_odBoxOk 2
      ⟨254, 255, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_27 :
    m9t12_04bbb_odBoxOk 2
      ⟨255, 256, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_28 :
    m9t12_04bbb_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_29 :
    m9t12_04bbb_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_30 :
    m9t12_04bbb_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_31 :
    m9t12_04bbb_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_32 :
    m9t12_04bbb_odBoxOk 2
      ⟨260, 261, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_33 :
    m9t12_04bbb_odBoxOk 2
      ⟨261, 262, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_34 :
    m9t12_04bbb_odBoxOk 2
      ⟨524, 525, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_35 :
    m9t12_04bbb_odBoxOk 2
      ⟨525, 526, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_36 :
    m9t12_04bbb_odBoxOk 2
      ⟨526, 527, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_37 :
    m9t12_04bbb_odBoxOk 2
      ⟨527, 528, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_38 :
    m9t12_04bbb_odBoxOk 2
      ⟨528, 529, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_39 :
    m9t12_04bbb_odBoxOk 2
      ⟨529, 530, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_40 :
    m9t12_04bbb_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_41 :
    m9t12_04bbb_odBoxOk 2
      ⟨531, 532, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_42 :
    m9t12_04bbb_odBoxOk 2
      ⟨532, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_43 :
    m9t12_04bbb_odBoxOk 2
      ⟨533, 534, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_44 :
    m9t12_04bbb_odBoxOk 2
      ⟨534, 535, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_45 :
    m9t12_04bbb_odBoxOk 2
      ⟨535, 536, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_46 :
    m9t12_04bbb_odBoxOk 2
      ⟨536, 537, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_47 :
    m9t12_04bbb_odBoxOk 2
      ⟨537, 538, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_48 :
    m9t12_04bbb_odBoxOk 2
      ⟨538, 539, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_49 :
    m9t12_04bbb_odBoxOk 2
      ⟨539, 540, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_50 :
    m9t12_04bbb_odBoxOk 2
      ⟨540, 541, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_51 :
    m9t12_04bbb_odBoxOk 2
      ⟨541, 542, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_52 :
    m9t12_04bbb_odBoxOk 2
      ⟨542, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_53 :
    m9t12_04bbb_odBoxOk 2
      ⟨543, 544, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_54 :
    m9t12_04bbb_odBoxOk 2
      ⟨544, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_55 :
    m9t12_04bbb_odBoxOk 2
      ⟨545, 546, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_56 :
    m9t12_04bbb_odBoxOk 2
      ⟨546, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_57 :
    m9t12_04bbb_odBoxOk 2
      ⟨547, 548, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_58 :
    m9t12_04bbb_odBoxOk 2
      ⟨548, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_59 :
    m9t12_04bbb_odBoxOk 2
      ⟨549, 550, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_60 :
    m9t12_04bbb_odBoxOk 2
      ⟨550, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_61 :
    m9t12_04bbb_odBoxOk 2
      ⟨551, 552, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_62 :
    m9t12_04bbb_odBoxOk 2
      ⟨552, 553, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_63 :
    m9t12_04bbb_odBoxOk 2
      ⟨553, 554, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_64 :
    m9t12_04bbb_odBoxOk 2
      ⟨277, 278, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_65 :
    m9t12_04bbb_odBoxOk 2
      ⟨278, 279, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_66 :
    m9t12_04bbb_odBoxOk 2
      ⟨279, 280, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_67 :
    m9t12_04bbb_odBoxOk 2
      ⟨280, 281, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_68 :
    m9t12_04bbb_odBoxOk 2
      ⟨281, 282, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_69 :
    m9t12_04bbb_odBoxOk 2
      ⟨282, 283, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_70 :
    m9t12_04bbb_odBoxOk 2
      ⟨283, 284, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_71 :
    m9t12_04bbb_odBoxOk 2
      ⟨284, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_72 :
    m9t12_04bbb_odBoxOk 2
      ⟨285, 286, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_73 :
    m9t12_04bbb_odBoxOk 2
      ⟨286, 287, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_74 :
    m9t12_04bbb_odBoxOk 2
      ⟨287, 288, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_75 :
    m9t12_04bbb_odBoxOk 2
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_76 :
    m9t12_04bbb_odBoxOk 2
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_77 :
    m9t12_04bbb_odBoxOk 2
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_78 :
    m9t12_04bbb_odBoxOk 2
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_79 :
    m9t12_04bbb_odBoxOk 2
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_80 :
    m9t12_04bbb_odBoxOk 2
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_81 :
    m9t12_04bbb_odBoxOk 2
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_82 :
    m9t12_04bbb_odBoxOk 2
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_83 :
    m9t12_04bbb_odBoxOk 2
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_84 :
    m9t12_04bbb_odBoxOk 2
      ⟨297, 298, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_85 :
    m9t12_04bbb_odBoxOk 2
      ⟨298, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_86 :
    m9t12_04bbb_odBoxOk 2
      ⟨299, 300, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_87 :
    m9t12_04bbb_odBoxOk 2
      ⟨300, 301, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_88 :
    m9t12_04bbb_odBoxOk 2
      ⟨301, 303, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_89 :
    m9t12_04bbb_odBoxOk 2
      ⟨303, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_90 :
    m9t12_04bbb_odBoxOk 2
      ⟨305, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_91 :
    m9t12_04bbb_odBoxOk 2
      ⟨307, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_92 :
    m9t12_04bbb_odBoxOk 2
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_93 :
    m9t12_04bbb_odBoxOk 2
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_94 :
    m9t12_04bbb_odBoxOk 2
      ⟨313, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_95 :
    m9t12_04bbb_odBoxOk 2
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_96 :
    m9t12_04bbb_odBoxOk 2
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_97 :
    m9t12_04bbb_odBoxOk 2
      ⟨319, 321, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_98 :
    m9t12_04bbb_odBoxOk 2
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_99 :
    m9t12_04bbb_odBoxOk 2
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_100 :
    m9t12_04bbb_odBoxOk 2
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_101 :
    m9t12_04bbb_odBoxOk 2
      ⟨327, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_102 :
    m9t12_04bbb_odBoxOk 2
      ⟨329, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_103 :
    m9t12_04bbb_odBoxOk 2
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_104 :
    m9t12_04bbb_odBoxOk 2
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_105 :
    m9t12_04bbb_odBoxOk 2
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_106 :
    m9t12_04bbb_odBoxOk 2
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_107 :
    m9t12_04bbb_odBoxOk 2
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_108 :
    m9t12_04bbb_odBoxOk 2
      ⟨341, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_109 :
    m9t12_04bbb_odBoxOk 2
      ⟨343, 345, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_110 :
    m9t12_04bbb_odBoxOk 2
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_111 :
    m9t12_04bbb_odBoxOk 2
      ⟨347, 349, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_112 :
    m9t12_04bbb_odBoxOk 2
      ⟨349, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_113 :
    m9t12_04bbb_odBoxOk 2
      ⟨351, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_114 :
    m9t12_04bbb_odBoxOk 2
      ⟨353, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_115 :
    m9t12_04bbb_odBoxOk 2
      ⟨355, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_116 :
    m9t12_04bbb_odBoxOk 2
      ⟨357, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_117 :
    m9t12_04bbb_odBoxOk 2
      ⟨359, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_118 :
    m9t12_04bbb_odBoxOk 2
      ⟨361, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_119 :
    m9t12_04bbb_odBoxOk 2
      ⟨363, 365, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_120 :
    m9t12_04bbb_odBoxOk 2
      ⟨365, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_121 :
    m9t12_04bbb_odBoxOk 2
      ⟨367, 369, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_122 :
    m9t12_04bbb_odBoxOk 2
      ⟨369, 373, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_123 :
    m9t12_04bbb_odBoxOk 2
      ⟨373, 377, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_124 :
    m9t12_04bbb_odBoxOk 2
      ⟨377, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_125 :
    m9t12_04bbb_odBoxOk 2
      ⟨381, 385, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_126 :
    m9t12_04bbb_odBoxOk 2
      ⟨385, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_127 :
    m9t12_04bbb_odBoxOk 2
      ⟨389, 393, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_128 :
    m9t12_04bbb_odBoxOk 2
      ⟨393, 397, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_129 :
    m9t12_04bbb_odBoxOk 2
      ⟨397, 401, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_130 :
    m9t12_04bbb_odBoxOk 2
      ⟨401, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_131 :
    m9t12_04bbb_odBoxOk 2
      ⟨405, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_132 :
    m9t12_04bbb_odBoxOk 2
      ⟨409, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_133 :
    m9t12_04bbb_odBoxOk 2
      ⟨413, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_134 :
    m9t12_04bbb_odBoxOk 2
      ⟨417, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_135 :
    m9t12_04bbb_odBoxOk 2
      ⟨421, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_136 :
    m9t12_04bbb_odBoxOk 2
      ⟨425, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_137 :
    m9t12_04bbb_odBoxOk 2
      ⟨429, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_138 :
    m9t12_04bbb_odBoxOk 2
      ⟨433, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_139 :
    m9t12_04bbb_odBoxOk 2
      ⟨437, 441, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_140 :
    m9t12_04bbb_odBoxOk 2
      ⟨441, 445, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_141 :
    m9t12_04bbb_odBoxOk 2
      ⟨445, 449, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_142 :
    m9t12_04bbb_odBoxOk 2
      ⟨449, 453, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_143 :
    m9t12_04bbb_odBoxOk 2
      ⟨453, 457, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_144 :
    m9t12_04bbb_odBoxOk 2
      ⟨457, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_145 :
    m9t12_04bbb_odBoxOk 2
      ⟨461, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_146 :
    m9t12_04bbb_odBoxOk 2
      ⟨465, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_147 :
    m9t12_04bbb_odBoxOk 2
      ⟨469, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_148 :
    m9t12_04bbb_odBoxOk 2
      ⟨473, 477, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_149 :
    m9t12_04bbb_odBoxOk 2
      ⟨477, 481, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_150 :
    m9t12_04bbb_odBoxOk 2
      ⟨481, 485, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_151 :
    m9t12_04bbb_odBoxOk 2
      ⟨485, 489, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_152 :
    m9t12_04bbb_odBoxOk 2
      ⟨489, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_153 :
    m9t12_04bbb_odBoxOk 2
      ⟨493, 497, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_154 :
    m9t12_04bbb_odBoxOk 2
      ⟨497, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_155 :
    m9t12_04bbb_odBoxOk 2
      ⟨501, 505, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_156 :
    m9t12_04bbb_odBoxOk 2
      ⟨505, 509, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_157 :
    m9t12_04bbb_odBoxOk 2
      ⟨509, 513, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_158 :
    m9t12_04bbb_odBoxOk 2
      ⟨513, 521, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_159 :
    m9t12_04bbb_odBoxOk 2
      ⟨521, 529, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_160 :
    m9t12_04bbb_odBoxOk 2
      ⟨529, 537, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_161 :
    m9t12_04bbb_odBoxOk 2
      ⟨537, 545, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_162 :
    m9t12_04bbb_odBoxOk 2
      ⟨545, 553, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_163 :
    m9t12_04bbb_odBoxOk 2
      ⟨553, 561, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_164 :
    m9t12_04bbb_odBoxOk 2
      ⟨561, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_165 :
    m9t12_04bbb_odBoxOk 2
      ⟨569, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_166 :
    m9t12_04bbb_odBoxOk 2
      ⟨577, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_167 :
    m9t12_04bbb_odBoxOk 2
      ⟨585, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_168 :
    m9t12_04bbb_odBoxOk 2
      ⟨593, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_169 :
    m9t12_04bbb_odBoxOk 2
      ⟨601, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_170 :
    m9t12_04bbb_odBoxOk 2
      ⟨609, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_171 :
    m9t12_04bbb_odBoxOk 2
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_172 :
    m9t12_04bbb_odBoxOk 2
      ⟨625, 641, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_173 :
    m9t12_04bbb_odBoxOk 2
      ⟨641, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_174 :
    m9t12_04bbb_odBoxOk 2
      ⟨657, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_175 :
    m9t12_04bbb_odBoxOk 2
      ⟨673, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_176 :
    m9t12_04bbb_odBoxOk 2
      ⟨689, 705, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_177 :
    m9t12_04bbb_odBoxOk 2
      ⟨705, 721, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_178 :
    m9t12_04bbb_odBoxOk 2
      ⟨721, 737, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_179 :
    m9t12_04bbb_odBoxOk 2
      ⟨737, 753, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_180 :
    m9t12_04bbb_odBoxOk 2
      ⟨753, 769, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_181 :
    m9t12_04bbb_odBoxOk 2
      ⟨769, 785, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_182 :
    m9t12_04bbb_odBoxOk 2
      ⟨785, 817, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_183 :
    m9t12_04bbb_odBoxOk 2
      ⟨817, 849, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_184 :
    m9t12_04bbb_odBoxOk 2
      ⟨849, 881, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_185 :
    m9t12_04bbb_odBoxOk 2
      ⟨881, 913, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_186 :
    m9t12_04bbb_odBoxOk 2
      ⟨913, 945, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_187 :
    m9t12_04bbb_odBoxOk 2
      ⟨945, 977, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_188 :
    m9t12_04bbb_odBoxOk 2
      ⟨977, 1009, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_189 :
    m9t12_04bbb_odBoxOk 2
      ⟨1009, 1041, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_190 :
    m9t12_04bbb_odBoxOk 2
      ⟨1041, 1073, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_191 :
    m9t12_04bbb_odBoxOk 2
      ⟨1073, 1137, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_192 :
    m9t12_04bbb_odBoxOk 2
      ⟨1137, 1201, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_193 :
    m9t12_04bbb_odBoxOk 2
      ⟨1201, 1265, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_194 :
    m9t12_04bbb_odBoxOk 2
      ⟨1265, 1329, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_195 :
    m9t12_04bbb_odBoxOk 2
      ⟨1329, 1393, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_196 :
    m9t12_04bbb_odBoxOk 2
      ⟨1393, 1457, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_197 :
    m9t12_04bbb_odBoxOk 2
      ⟨1457, 1521, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_198 :
    m9t12_04bbb_odBoxOk 2
      ⟨1521, 1585, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_199 :
    m9t12_04bbb_odBoxOk 2
      ⟨1585, 1713, 64, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_200 :
    m9t12_04bbb_odBoxOk 2
      ⟨1713, 1841, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_201 :
    m9t12_04bbb_odBoxOk 2
      ⟨1841, 1969, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_202 :
    m9t12_04bbb_odBoxOk 2
      ⟨1969, 2097, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_203 :
    m9t12_04bbb_odBoxOk 2
      ⟨2097, 2225, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_204 :
    m9t12_04bbb_odBoxOk 2
      ⟨2225, 2353, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_205 :
    m9t12_04bbb_odBoxOk 2
      ⟨2353, 2481, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_206 :
    m9t12_04bbb_odBoxOk 2
      ⟨2481, 2609, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_207 :
    m9t12_04bbb_odBoxOk 2
      ⟨2609, 2865, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_208 :
    m9t12_04bbb_odBoxOk 2
      ⟨2865, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_04bbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbb_pPos m9t12_04bbb_pNeg m9t12_04bbb_pPosCol m9t12_04bbb_pNegCol
      2067 2068 5625 5626 4000 2
      48 1
      550 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbb_pPos m9t12_04bbb_pNeg m9t12_04bbb_pPosCol m9t12_04bbb_pNegCol
      2067 2068 5625 5626 4000 2
      48 1
      3 1 (m9t12_04bbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_59 <|
  hr
private theorem m9t12_04bbb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbb_pPos m9t12_04bbb_pNeg m9t12_04bbb_pPosCol m9t12_04bbb_pNegCol
      2067 2068 5625 5626 4000 2
      48 1
      365 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbb_pPos m9t12_04bbb_pNeg m9t12_04bbb_pPosCol m9t12_04bbb_pNegCol
      2067 2068 5625 5626 4000 2
      48 1
      550 128 (m9t12_04bbb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_119 <|
  hr
private theorem m9t12_04bbb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbb_pPos m9t12_04bbb_pNeg m9t12_04bbb_pPosCol m9t12_04bbb_pNegCol
      2067 2068 5625 5626 4000 2
      48 1
      753 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbb_pPos m9t12_04bbb_pNeg m9t12_04bbb_pPosCol m9t12_04bbb_pNegCol
      2067 2068 5625 5626 4000 2
      48 1
      365 64 (m9t12_04bbb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_179 <|
  hr
private theorem m9t12_04bbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbb_pPos m9t12_04bbb_pNeg m9t12_04bbb_pPosCol m9t12_04bbb_pNegCol
      2067 2068 5625 5626 4000 2
      48 1
      753 64 m9t12_04bbb_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_04bbb_od2_208 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t12_04bbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_04bbb_pPos m9t12_04bbb_pNeg m9t12_04bbb_pPosCol m9t12_04bbb_pNegCol
      2067 2068 5625 5626 4000 2
      48 1
      3 1 m9t12_04bbb_od2_boxes = true :=
  m9t12_04bbb_od2_ok_s0 <|
  m9t12_04bbb_od2_ok_s1 <|
  m9t12_04bbb_od2_ok_s2 <|
  m9t12_04bbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
