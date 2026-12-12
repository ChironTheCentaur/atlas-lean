/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q100Core

/-!
# Mixed Odd Chunk 2 for `[0.517,0.5177]x[1.3955,1.396]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6q1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_00_od2_0 :
    b6q1_00_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_1 :
    b6q1_00_odBoxOk 2
      ⟨25, 26, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_2 :
    b6q1_00_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_3 :
    b6q1_00_odBoxOk 2
      ⟨53, 54, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_4 :
    b6q1_00_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_5 :
    b6q1_00_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_6 :
    b6q1_00_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_7 :
    b6q1_00_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_8 :
    b6q1_00_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_9 :
    b6q1_00_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_10 :
    b6q1_00_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_11 :
    b6q1_00_odBoxOk 2
      ⟨117, 118, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_12 :
    b6q1_00_odBoxOk 2
      ⟨118, 119, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_13 :
    b6q1_00_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_14 :
    b6q1_00_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_15 :
    b6q1_00_odBoxOk 2
      ⟨121, 122, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_16 :
    b6q1_00_odBoxOk 2
      ⟨122, 123, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_17 :
    b6q1_00_odBoxOk 2
      ⟨123, 124, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_18 :
    b6q1_00_odBoxOk 2
      ⟨248, 249, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_19 :
    b6q1_00_odBoxOk 2
      ⟨249, 250, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_20 :
    b6q1_00_odBoxOk 2
      ⟨250, 251, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_21 :
    b6q1_00_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_22 :
    b6q1_00_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_23 :
    b6q1_00_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_24 :
    b6q1_00_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_25 :
    b6q1_00_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_26 :
    b6q1_00_odBoxOk 2
      ⟨256, 257, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_27 :
    b6q1_00_odBoxOk 2
      ⟨257, 258, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_28 :
    b6q1_00_odBoxOk 2
      ⟨258, 259, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_29 :
    b6q1_00_odBoxOk 2
      ⟨259, 260, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_30 :
    b6q1_00_odBoxOk 2
      ⟨260, 261, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_31 :
    b6q1_00_odBoxOk 2
      ⟨261, 262, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_32 :
    b6q1_00_odBoxOk 2
      ⟨262, 263, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_33 :
    b6q1_00_odBoxOk 2
      ⟨263, 264, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_34 :
    b6q1_00_odBoxOk 2
      ⟨264, 265, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_35 :
    b6q1_00_odBoxOk 2
      ⟨265, 266, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_36 :
    b6q1_00_odBoxOk 2
      ⟨266, 267, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_37 :
    b6q1_00_odBoxOk 2
      ⟨267, 268, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_38 :
    b6q1_00_odBoxOk 2
      ⟨268, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_39 :
    b6q1_00_odBoxOk 2
      ⟨269, 270, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_40 :
    b6q1_00_odBoxOk 2
      ⟨270, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_41 :
    b6q1_00_odBoxOk 2
      ⟨271, 272, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_42 :
    b6q1_00_odBoxOk 2
      ⟨272, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_43 :
    b6q1_00_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_44 :
    b6q1_00_odBoxOk 2
      ⟨274, 275, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_45 :
    b6q1_00_odBoxOk 2
      ⟨275, 276, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_46 :
    b6q1_00_odBoxOk 2
      ⟨276, 277, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_47 :
    b6q1_00_odBoxOk 2
      ⟨277, 278, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_48 :
    b6q1_00_odBoxOk 2
      ⟨278, 279, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_49 :
    b6q1_00_odBoxOk 2
      ⟨279, 280, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_50 :
    b6q1_00_odBoxOk 2
      ⟨280, 281, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_51 :
    b6q1_00_odBoxOk 2
      ⟨281, 282, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_52 :
    b6q1_00_odBoxOk 2
      ⟨141, 142, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_53 :
    b6q1_00_odBoxOk 2
      ⟨142, 143, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_54 :
    b6q1_00_odBoxOk 2
      ⟨143, 144, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_55 :
    b6q1_00_odBoxOk 2
      ⟨144, 145, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_56 :
    b6q1_00_odBoxOk 2
      ⟨145, 146, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_57 :
    b6q1_00_odBoxOk 2
      ⟨146, 147, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_58 :
    b6q1_00_odBoxOk 2
      ⟨147, 148, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_59 :
    b6q1_00_odBoxOk 2
      ⟨148, 149, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_60 :
    b6q1_00_odBoxOk 2
      ⟨149, 150, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_61 :
    b6q1_00_odBoxOk 2
      ⟨150, 151, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_62 :
    b6q1_00_odBoxOk 2
      ⟨151, 152, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_63 :
    b6q1_00_odBoxOk 2
      ⟨152, 153, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_64 :
    b6q1_00_odBoxOk 2
      ⟨153, 154, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_65 :
    b6q1_00_odBoxOk 2
      ⟨154, 155, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_66 :
    b6q1_00_odBoxOk 2
      ⟨155, 156, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_67 :
    b6q1_00_odBoxOk 2
      ⟨156, 157, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_68 :
    b6q1_00_odBoxOk 2
      ⟨157, 158, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_69 :
    b6q1_00_odBoxOk 2
      ⟨158, 159, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_70 :
    b6q1_00_odBoxOk 2
      ⟨159, 160, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_71 :
    b6q1_00_odBoxOk 2
      ⟨160, 161, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_72 :
    b6q1_00_odBoxOk 2
      ⟨161, 162, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_73 :
    b6q1_00_odBoxOk 2
      ⟨162, 163, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_74 :
    b6q1_00_odBoxOk 2
      ⟨163, 164, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_75 :
    b6q1_00_odBoxOk 2
      ⟨164, 165, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_76 :
    b6q1_00_odBoxOk 2
      ⟨165, 166, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_77 :
    b6q1_00_odBoxOk 2
      ⟨332, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_78 :
    b6q1_00_odBoxOk 2
      ⟨333, 334, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_79 :
    b6q1_00_odBoxOk 2
      ⟨334, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_80 :
    b6q1_00_odBoxOk 2
      ⟨335, 336, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_81 :
    b6q1_00_odBoxOk 2
      ⟨336, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_82 :
    b6q1_00_odBoxOk 2
      ⟨337, 338, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_83 :
    b6q1_00_odBoxOk 2
      ⟨338, 339, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_84 :
    b6q1_00_odBoxOk 2
      ⟨339, 340, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_85 :
    b6q1_00_odBoxOk 2
      ⟨340, 341, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_86 :
    b6q1_00_odBoxOk 2
      ⟨341, 342, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_87 :
    b6q1_00_odBoxOk 2
      ⟨342, 343, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_88 :
    b6q1_00_odBoxOk 2
      ⟨343, 344, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_89 :
    b6q1_00_odBoxOk 2
      ⟨344, 345, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_90 :
    b6q1_00_odBoxOk 2
      ⟨345, 346, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_91 :
    b6q1_00_odBoxOk 2
      ⟨346, 347, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_92 :
    b6q1_00_odBoxOk 2
      ⟨347, 348, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_93 :
    b6q1_00_odBoxOk 2
      ⟨348, 349, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_94 :
    b6q1_00_odBoxOk 2
      ⟨349, 350, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_95 :
    b6q1_00_odBoxOk 2
      ⟨350, 351, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_96 :
    b6q1_00_odBoxOk 2
      ⟨351, 352, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_97 :
    b6q1_00_odBoxOk 2
      ⟨352, 353, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_98 :
    b6q1_00_odBoxOk 2
      ⟨353, 354, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_99 :
    b6q1_00_odBoxOk 2
      ⟨354, 355, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_100 :
    b6q1_00_odBoxOk 2
      ⟨355, 356, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_101 :
    b6q1_00_odBoxOk 2
      ⟨356, 357, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_102 :
    b6q1_00_odBoxOk 2
      ⟨357, 358, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_103 :
    b6q1_00_odBoxOk 2
      ⟨358, 359, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_104 :
    b6q1_00_odBoxOk 2
      ⟨359, 360, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_105 :
    b6q1_00_odBoxOk 2
      ⟨360, 361, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_106 :
    b6q1_00_odBoxOk 2
      ⟨361, 362, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_107 :
    b6q1_00_odBoxOk 2
      ⟨362, 363, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_108 :
    b6q1_00_odBoxOk 2
      ⟨363, 364, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_109 :
    b6q1_00_odBoxOk 2
      ⟨364, 365, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_110 :
    b6q1_00_odBoxOk 2
      ⟨365, 366, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_111 :
    b6q1_00_odBoxOk 2
      ⟨366, 367, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_112 :
    b6q1_00_odBoxOk 2
      ⟨367, 368, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_113 :
    b6q1_00_odBoxOk 2
      ⟨368, 369, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_114 :
    b6q1_00_odBoxOk 2
      ⟨369, 370, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_115 :
    b6q1_00_odBoxOk 2
      ⟨370, 371, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_116 :
    b6q1_00_odBoxOk 2
      ⟨371, 372, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_117 :
    b6q1_00_odBoxOk 2
      ⟨372, 373, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_118 :
    b6q1_00_odBoxOk 2
      ⟨373, 374, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_119 :
    b6q1_00_odBoxOk 2
      ⟨374, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_120 :
    b6q1_00_odBoxOk 2
      ⟨375, 376, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_121 :
    b6q1_00_odBoxOk 2
      ⟨376, 377, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_122 :
    b6q1_00_odBoxOk 2
      ⟨377, 378, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_123 :
    b6q1_00_odBoxOk 2
      ⟨378, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_124 :
    b6q1_00_odBoxOk 2
      ⟨379, 381, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_125 :
    b6q1_00_odBoxOk 2
      ⟨381, 383, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_126 :
    b6q1_00_odBoxOk 2
      ⟨383, 385, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_127 :
    b6q1_00_odBoxOk 2
      ⟨385, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_128 :
    b6q1_00_odBoxOk 2
      ⟨387, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_129 :
    b6q1_00_odBoxOk 2
      ⟨389, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_130 :
    b6q1_00_odBoxOk 2
      ⟨391, 393, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_131 :
    b6q1_00_odBoxOk 2
      ⟨393, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_132 :
    b6q1_00_odBoxOk 2
      ⟨395, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_133 :
    b6q1_00_odBoxOk 2
      ⟨397, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_134 :
    b6q1_00_odBoxOk 2
      ⟨399, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_135 :
    b6q1_00_odBoxOk 2
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_136 :
    b6q1_00_odBoxOk 2
      ⟨403, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_137 :
    b6q1_00_odBoxOk 2
      ⟨405, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_138 :
    b6q1_00_odBoxOk 2
      ⟨407, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_139 :
    b6q1_00_odBoxOk 2
      ⟨409, 411, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_140 :
    b6q1_00_odBoxOk 2
      ⟨411, 413, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_141 :
    b6q1_00_odBoxOk 2
      ⟨413, 415, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_142 :
    b6q1_00_odBoxOk 2
      ⟨415, 417, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_143 :
    b6q1_00_odBoxOk 2
      ⟨417, 421, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_144 :
    b6q1_00_odBoxOk 2
      ⟨421, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_145 :
    b6q1_00_odBoxOk 2
      ⟨425, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_146 :
    b6q1_00_odBoxOk 2
      ⟨429, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_147 :
    b6q1_00_odBoxOk 2
      ⟨433, 437, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_148 :
    b6q1_00_odBoxOk 2
      ⟨437, 441, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_149 :
    b6q1_00_odBoxOk 2
      ⟨441, 445, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_150 :
    b6q1_00_odBoxOk 2
      ⟨445, 449, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_151 :
    b6q1_00_odBoxOk 2
      ⟨449, 453, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_152 :
    b6q1_00_odBoxOk 2
      ⟨453, 457, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_153 :
    b6q1_00_odBoxOk 2
      ⟨457, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_154 :
    b6q1_00_odBoxOk 2
      ⟨461, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_155 :
    b6q1_00_odBoxOk 2
      ⟨465, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_156 :
    b6q1_00_odBoxOk 2
      ⟨469, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_157 :
    b6q1_00_odBoxOk 2
      ⟨473, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_158 :
    b6q1_00_odBoxOk 2
      ⟨477, 481, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_159 :
    b6q1_00_odBoxOk 2
      ⟨481, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_160 :
    b6q1_00_odBoxOk 2
      ⟨485, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_161 :
    b6q1_00_odBoxOk 2
      ⟨489, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_162 :
    b6q1_00_odBoxOk 2
      ⟨493, 497, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_163 :
    b6q1_00_odBoxOk 2
      ⟨497, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_164 :
    b6q1_00_odBoxOk 2
      ⟨501, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_165 :
    b6q1_00_odBoxOk 2
      ⟨505, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_166 :
    b6q1_00_odBoxOk 2
      ⟨509, 517, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_167 :
    b6q1_00_odBoxOk 2
      ⟨517, 525, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_168 :
    b6q1_00_odBoxOk 2
      ⟨525, 533, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_169 :
    b6q1_00_odBoxOk 2
      ⟨533, 541, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_170 :
    b6q1_00_odBoxOk 2
      ⟨541, 549, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_171 :
    b6q1_00_odBoxOk 2
      ⟨549, 557, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_172 :
    b6q1_00_odBoxOk 2
      ⟨557, 565, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_173 :
    b6q1_00_odBoxOk 2
      ⟨565, 573, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_174 :
    b6q1_00_odBoxOk 2
      ⟨573, 581, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_175 :
    b6q1_00_odBoxOk 2
      ⟨581, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_176 :
    b6q1_00_odBoxOk 2
      ⟨589, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_177 :
    b6q1_00_odBoxOk 2
      ⟨597, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_178 :
    b6q1_00_odBoxOk 2
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_179 :
    b6q1_00_odBoxOk 2
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_180 :
    b6q1_00_odBoxOk 2
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_181 :
    b6q1_00_odBoxOk 2
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_182 :
    b6q1_00_odBoxOk 2
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_183 :
    b6q1_00_odBoxOk 2
      ⟨645, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_184 :
    b6q1_00_odBoxOk 2
      ⟨653, 661, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_185 :
    b6q1_00_odBoxOk 2
      ⟨661, 669, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_186 :
    b6q1_00_odBoxOk 2
      ⟨669, 677, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_187 :
    b6q1_00_odBoxOk 2
      ⟨677, 685, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_188 :
    b6q1_00_odBoxOk 2
      ⟨685, 701, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_189 :
    b6q1_00_odBoxOk 2
      ⟨701, 717, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_190 :
    b6q1_00_odBoxOk 2
      ⟨717, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_191 :
    b6q1_00_odBoxOk 2
      ⟨733, 749, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_192 :
    b6q1_00_odBoxOk 2
      ⟨749, 765, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_193 :
    b6q1_00_odBoxOk 2
      ⟨765, 781, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_194 :
    b6q1_00_odBoxOk 2
      ⟨781, 797, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_195 :
    b6q1_00_odBoxOk 2
      ⟨797, 813, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_196 :
    b6q1_00_odBoxOk 2
      ⟨813, 829, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_197 :
    b6q1_00_odBoxOk 2
      ⟨829, 845, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_198 :
    b6q1_00_odBoxOk 2
      ⟨845, 861, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_199 :
    b6q1_00_odBoxOk 2
      ⟨861, 877, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_200 :
    b6q1_00_odBoxOk 2
      ⟨877, 893, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_201 :
    b6q1_00_odBoxOk 2
      ⟨893, 909, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_202 :
    b6q1_00_odBoxOk 2
      ⟨909, 925, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_203 :
    b6q1_00_odBoxOk 2
      ⟨925, 941, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_204 :
    b6q1_00_odBoxOk 2
      ⟨941, 957, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_205 :
    b6q1_00_odBoxOk 2
      ⟨957, 989, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_206 :
    b6q1_00_odBoxOk 2
      ⟨989, 1021, 64, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_207 :
    b6q1_00_odBoxOk 2
      ⟨1021, 1053, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_208 :
    b6q1_00_odBoxOk 2
      ⟨1053, 1085, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_209 :
    b6q1_00_odBoxOk 2
      ⟨1085, 1117, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_210 :
    b6q1_00_odBoxOk 2
      ⟨1117, 1149, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_211 :
    b6q1_00_odBoxOk 2
      ⟨1149, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_212 :
    b6q1_00_odBoxOk 2
      ⟨1181, 1213, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_213 :
    b6q1_00_odBoxOk 2
      ⟨1213, 1245, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_214 :
    b6q1_00_odBoxOk 2
      ⟨1245, 1277, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_215 :
    b6q1_00_odBoxOk 2
      ⟨1277, 1309, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_216 :
    b6q1_00_odBoxOk 2
      ⟨1309, 1341, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_217 :
    b6q1_00_odBoxOk 2
      ⟨1341, 1373, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_218 :
    b6q1_00_odBoxOk 2
      ⟨1373, 1405, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_219 :
    b6q1_00_odBoxOk 2
      ⟨1405, 1437, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_220 :
    b6q1_00_odBoxOk 2
      ⟨1437, 1501, 64, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_221 :
    b6q1_00_odBoxOk 2
      ⟨1501, 1565, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_222 :
    b6q1_00_odBoxOk 2
      ⟨1565, 1629, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_223 :
    b6q1_00_odBoxOk 2
      ⟨1629, 1693, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_224 :
    b6q1_00_odBoxOk 2
      ⟨1693, 1757, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_225 :
    b6q1_00_odBoxOk 2
      ⟨1757, 1821, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_226 :
    b6q1_00_odBoxOk 2
      ⟨1821, 1885, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_227 :
    b6q1_00_odBoxOk 2
      ⟨1885, 1949, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_228 :
    b6q1_00_odBoxOk 2
      ⟨1949, 2013, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_229 :
    b6q1_00_odBoxOk 2
      ⟨2013, 2077, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_230 :
    b6q1_00_odBoxOk 2
      ⟨2077, 2141, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_231 :
    b6q1_00_odBoxOk 2
      ⟨2141, 2205, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_232 :
    b6q1_00_odBoxOk 2
      ⟨2205, 2269, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_233 :
    b6q1_00_odBoxOk 2
      ⟨2269, 2333, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_234 :
    b6q1_00_odBoxOk 2
      ⟨2333, 2397, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_235 :
    b6q1_00_odBoxOk 2
      ⟨2397, 2525, 64, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_236 :
    b6q1_00_odBoxOk 2
      ⟨2525, 2653, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_237 :
    b6q1_00_odBoxOk 2
      ⟨2653, 2781, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_238 :
    b6q1_00_odBoxOk 2
      ⟨2781, 2909, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_239 :
    b6q1_00_odBoxOk 2
      ⟨2909, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_00_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_00_pPos b6q1_00_pNeg b6q1_00_pPosCol b6q1_00_pNegCol
      5170 5177 13955 13960 10000 2
      48 1
      149 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_00_pPos b6q1_00_pNeg b6q1_00_pPosCol b6q1_00_pNegCol
      5170 5177 13955 13960 10000 2
      48 1
      3 1 (b6q1_00_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_59 <|
  hr
private theorem b6q1_00_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_00_pPos b6q1_00_pNeg b6q1_00_pPosCol b6q1_00_pNegCol
      5170 5177 13955 13960 10000 2
      48 1
      375 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_00_pPos b6q1_00_pNeg b6q1_00_pPosCol b6q1_00_pNegCol
      5170 5177 13955 13960 10000 2
      48 1
      149 32 (b6q1_00_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_119 <|
  hr
private theorem b6q1_00_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_00_pPos b6q1_00_pNeg b6q1_00_pPosCol b6q1_00_pNegCol
      5170 5177 13955 13960 10000 2
      48 1
      621 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_00_pPos b6q1_00_pNeg b6q1_00_pPosCol b6q1_00_pNegCol
      5170 5177 13955 13960 10000 2
      48 1
      375 64 (b6q1_00_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_179 <|
  hr
private theorem b6q1_00_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_00_pPos b6q1_00_pNeg b6q1_00_pPosCol b6q1_00_pNegCol
      5170 5177 13955 13960 10000 2
      48 1
      621 64 b6q1_00_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_00_od2_239 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6q1_00_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_00_pPos b6q1_00_pNeg b6q1_00_pPosCol b6q1_00_pNegCol
      5170 5177 13955 13960 10000 2
      48 1
      3 1 b6q1_00_od2_boxes = true :=
  b6q1_00_od2_ok_s0 <|
  b6q1_00_od2_ok_s1 <|
  b6q1_00_od2_ok_s2 <|
  b6q1_00_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
