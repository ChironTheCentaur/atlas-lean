/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R101aababaaCore

/-!
# Mixed Odd Chunk 2 for `[0.517,0.517044]x[1.397375,1.397438]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6r1_01aababaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_01aababaa_od2_0 :
    b6r1_01aababaa_odBoxOk 2
      ⟨24, 25, 8, 45, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_1 :
    b6r1_01aababaa_odBoxOk 2
      ⟨25, 26, 8, 45, 11, 3, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_2 :
    b6r1_01aababaa_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_3 :
    b6r1_01aababaa_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 3, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_4 :
    b6r1_01aababaa_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_5 :
    b6r1_01aababaa_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_6 :
    b6r1_01aababaa_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_7 :
    b6r1_01aababaa_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_8 :
    b6r1_01aababaa_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_9 :
    b6r1_01aababaa_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_10 :
    b6r1_01aababaa_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_11 :
    b6r1_01aababaa_odBoxOk 2
      ⟨117, 118, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_12 :
    b6r1_01aababaa_odBoxOk 2
      ⟨118, 119, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_13 :
    b6r1_01aababaa_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_14 :
    b6r1_01aababaa_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_15 :
    b6r1_01aababaa_odBoxOk 2
      ⟨121, 122, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_16 :
    b6r1_01aababaa_odBoxOk 2
      ⟨122, 123, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_17 :
    b6r1_01aababaa_odBoxOk 2
      ⟨123, 124, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_18 :
    b6r1_01aababaa_odBoxOk 2
      ⟨124, 125, 32, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_19 :
    b6r1_01aababaa_odBoxOk 2
      ⟨250, 251, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_20 :
    b6r1_01aababaa_odBoxOk 2
      ⟨251, 252, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_21 :
    b6r1_01aababaa_odBoxOk 2
      ⟨252, 253, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_22 :
    b6r1_01aababaa_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_23 :
    b6r1_01aababaa_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_24 :
    b6r1_01aababaa_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_25 :
    b6r1_01aababaa_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_26 :
    b6r1_01aababaa_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_27 :
    b6r1_01aababaa_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_28 :
    b6r1_01aababaa_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_29 :
    b6r1_01aababaa_odBoxOk 2
      ⟨260, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_30 :
    b6r1_01aababaa_odBoxOk 2
      ⟨261, 262, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_31 :
    b6r1_01aababaa_odBoxOk 2
      ⟨262, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_32 :
    b6r1_01aababaa_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_33 :
    b6r1_01aababaa_odBoxOk 2
      ⟨264, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_34 :
    b6r1_01aababaa_odBoxOk 2
      ⟨265, 266, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_35 :
    b6r1_01aababaa_odBoxOk 2
      ⟨266, 267, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_36 :
    b6r1_01aababaa_odBoxOk 2
      ⟨267, 268, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_37 :
    b6r1_01aababaa_odBoxOk 2
      ⟨268, 269, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_38 :
    b6r1_01aababaa_odBoxOk 2
      ⟨269, 270, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_39 :
    b6r1_01aababaa_odBoxOk 2
      ⟨270, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_40 :
    b6r1_01aababaa_odBoxOk 2
      ⟨271, 272, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_41 :
    b6r1_01aababaa_odBoxOk 2
      ⟨272, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_42 :
    b6r1_01aababaa_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_43 :
    b6r1_01aababaa_odBoxOk 2
      ⟨274, 275, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_44 :
    b6r1_01aababaa_odBoxOk 2
      ⟨275, 276, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_45 :
    b6r1_01aababaa_odBoxOk 2
      ⟨276, 277, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_46 :
    b6r1_01aababaa_odBoxOk 2
      ⟨277, 278, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_47 :
    b6r1_01aababaa_odBoxOk 2
      ⟨278, 279, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_48 :
    b6r1_01aababaa_odBoxOk 2
      ⟨279, 280, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_49 :
    b6r1_01aababaa_odBoxOk 2
      ⟨140, 141, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_50 :
    b6r1_01aababaa_odBoxOk 2
      ⟨141, 142, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_51 :
    b6r1_01aababaa_odBoxOk 2
      ⟨142, 143, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_52 :
    b6r1_01aababaa_odBoxOk 2
      ⟨143, 144, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_53 :
    b6r1_01aababaa_odBoxOk 2
      ⟨144, 145, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_54 :
    b6r1_01aababaa_odBoxOk 2
      ⟨145, 146, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_55 :
    b6r1_01aababaa_odBoxOk 2
      ⟨146, 147, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_56 :
    b6r1_01aababaa_odBoxOk 2
      ⟨147, 148, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_57 :
    b6r1_01aababaa_odBoxOk 2
      ⟨148, 149, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_58 :
    b6r1_01aababaa_odBoxOk 2
      ⟨149, 150, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_59 :
    b6r1_01aababaa_odBoxOk 2
      ⟨150, 151, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_60 :
    b6r1_01aababaa_odBoxOk 2
      ⟨151, 152, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_61 :
    b6r1_01aababaa_odBoxOk 2
      ⟨152, 153, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_62 :
    b6r1_01aababaa_odBoxOk 2
      ⟨153, 154, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_63 :
    b6r1_01aababaa_odBoxOk 2
      ⟨154, 155, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_64 :
    b6r1_01aababaa_odBoxOk 2
      ⟨155, 156, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_65 :
    b6r1_01aababaa_odBoxOk 2
      ⟨156, 157, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_66 :
    b6r1_01aababaa_odBoxOk 2
      ⟨157, 158, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_67 :
    b6r1_01aababaa_odBoxOk 2
      ⟨158, 159, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_68 :
    b6r1_01aababaa_odBoxOk 2
      ⟨159, 160, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_69 :
    b6r1_01aababaa_odBoxOk 2
      ⟨160, 161, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_70 :
    b6r1_01aababaa_odBoxOk 2
      ⟨161, 162, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_71 :
    b6r1_01aababaa_odBoxOk 2
      ⟨162, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_72 :
    b6r1_01aababaa_odBoxOk 2
      ⟨163, 164, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_73 :
    b6r1_01aababaa_odBoxOk 2
      ⟨164, 165, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_74 :
    b6r1_01aababaa_odBoxOk 2
      ⟨165, 166, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_75 :
    b6r1_01aababaa_odBoxOk 2
      ⟨166, 167, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_76 :
    b6r1_01aababaa_odBoxOk 2
      ⟨167, 168, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_77 :
    b6r1_01aababaa_odBoxOk 2
      ⟨168, 169, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_78 :
    b6r1_01aababaa_odBoxOk 2
      ⟨169, 170, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_79 :
    b6r1_01aababaa_odBoxOk 2
      ⟨170, 171, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_80 :
    b6r1_01aababaa_odBoxOk 2
      ⟨171, 172, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_81 :
    b6r1_01aababaa_odBoxOk 2
      ⟨172, 173, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_82 :
    b6r1_01aababaa_odBoxOk 2
      ⟨346, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_83 :
    b6r1_01aababaa_odBoxOk 2
      ⟨347, 348, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_84 :
    b6r1_01aababaa_odBoxOk 2
      ⟨348, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_85 :
    b6r1_01aababaa_odBoxOk 2
      ⟨349, 350, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_86 :
    b6r1_01aababaa_odBoxOk 2
      ⟨350, 351, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_87 :
    b6r1_01aababaa_odBoxOk 2
      ⟨351, 352, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_88 :
    b6r1_01aababaa_odBoxOk 2
      ⟨352, 353, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_89 :
    b6r1_01aababaa_odBoxOk 2
      ⟨353, 354, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_90 :
    b6r1_01aababaa_odBoxOk 2
      ⟨354, 355, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_91 :
    b6r1_01aababaa_odBoxOk 2
      ⟨355, 356, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_92 :
    b6r1_01aababaa_odBoxOk 2
      ⟨356, 357, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_93 :
    b6r1_01aababaa_odBoxOk 2
      ⟨357, 358, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_94 :
    b6r1_01aababaa_odBoxOk 2
      ⟨358, 359, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_95 :
    b6r1_01aababaa_odBoxOk 2
      ⟨359, 360, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_96 :
    b6r1_01aababaa_odBoxOk 2
      ⟨360, 361, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_97 :
    b6r1_01aababaa_odBoxOk 2
      ⟨361, 362, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_98 :
    b6r1_01aababaa_odBoxOk 2
      ⟨362, 363, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_99 :
    b6r1_01aababaa_odBoxOk 2
      ⟨363, 364, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_100 :
    b6r1_01aababaa_odBoxOk 2
      ⟨364, 365, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_101 :
    b6r1_01aababaa_odBoxOk 2
      ⟨365, 366, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_102 :
    b6r1_01aababaa_odBoxOk 2
      ⟨366, 367, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_103 :
    b6r1_01aababaa_odBoxOk 2
      ⟨367, 368, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_104 :
    b6r1_01aababaa_odBoxOk 2
      ⟨368, 369, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_105 :
    b6r1_01aababaa_odBoxOk 2
      ⟨369, 370, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_106 :
    b6r1_01aababaa_odBoxOk 2
      ⟨370, 371, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_107 :
    b6r1_01aababaa_odBoxOk 2
      ⟨371, 372, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_108 :
    b6r1_01aababaa_odBoxOk 2
      ⟨372, 373, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_109 :
    b6r1_01aababaa_odBoxOk 2
      ⟨373, 374, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_110 :
    b6r1_01aababaa_odBoxOk 2
      ⟨374, 375, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_111 :
    b6r1_01aababaa_odBoxOk 2
      ⟨375, 376, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_112 :
    b6r1_01aababaa_odBoxOk 2
      ⟨376, 377, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_113 :
    b6r1_01aababaa_odBoxOk 2
      ⟨377, 378, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_114 :
    b6r1_01aababaa_odBoxOk 2
      ⟨378, 379, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_115 :
    b6r1_01aababaa_odBoxOk 2
      ⟨379, 380, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_116 :
    b6r1_01aababaa_odBoxOk 2
      ⟨380, 381, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_117 :
    b6r1_01aababaa_odBoxOk 2
      ⟨381, 382, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_118 :
    b6r1_01aababaa_odBoxOk 2
      ⟨382, 383, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_119 :
    b6r1_01aababaa_odBoxOk 2
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_120 :
    b6r1_01aababaa_odBoxOk 2
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_121 :
    b6r1_01aababaa_odBoxOk 2
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_122 :
    b6r1_01aababaa_odBoxOk 2
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_123 :
    b6r1_01aababaa_odBoxOk 2
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_124 :
    b6r1_01aababaa_odBoxOk 2
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_125 :
    b6r1_01aababaa_odBoxOk 2
      ⟨389, 390, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_126 :
    b6r1_01aababaa_odBoxOk 2
      ⟨390, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_127 :
    b6r1_01aababaa_odBoxOk 2
      ⟨391, 393, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_128 :
    b6r1_01aababaa_odBoxOk 2
      ⟨393, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_129 :
    b6r1_01aababaa_odBoxOk 2
      ⟨395, 397, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_130 :
    b6r1_01aababaa_odBoxOk 2
      ⟨397, 399, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_131 :
    b6r1_01aababaa_odBoxOk 2
      ⟨399, 401, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_132 :
    b6r1_01aababaa_odBoxOk 2
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_133 :
    b6r1_01aababaa_odBoxOk 2
      ⟨403, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_134 :
    b6r1_01aababaa_odBoxOk 2
      ⟨405, 407, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_135 :
    b6r1_01aababaa_odBoxOk 2
      ⟨407, 409, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_136 :
    b6r1_01aababaa_odBoxOk 2
      ⟨409, 411, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_137 :
    b6r1_01aababaa_odBoxOk 2
      ⟨411, 413, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_138 :
    b6r1_01aababaa_odBoxOk 2
      ⟨413, 415, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_139 :
    b6r1_01aababaa_odBoxOk 2
      ⟨415, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_140 :
    b6r1_01aababaa_odBoxOk 2
      ⟨417, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_141 :
    b6r1_01aababaa_odBoxOk 2
      ⟨419, 421, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_142 :
    b6r1_01aababaa_odBoxOk 2
      ⟨421, 423, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_143 :
    b6r1_01aababaa_odBoxOk 2
      ⟨423, 425, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_144 :
    b6r1_01aababaa_odBoxOk 2
      ⟨425, 427, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_145 :
    b6r1_01aababaa_odBoxOk 2
      ⟨427, 429, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_146 :
    b6r1_01aababaa_odBoxOk 2
      ⟨429, 431, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_147 :
    b6r1_01aababaa_odBoxOk 2
      ⟨431, 435, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_148 :
    b6r1_01aababaa_odBoxOk 2
      ⟨435, 439, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_149 :
    b6r1_01aababaa_odBoxOk 2
      ⟨439, 443, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_150 :
    b6r1_01aababaa_odBoxOk 2
      ⟨443, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_151 :
    b6r1_01aababaa_odBoxOk 2
      ⟨447, 451, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_152 :
    b6r1_01aababaa_odBoxOk 2
      ⟨451, 455, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_153 :
    b6r1_01aababaa_odBoxOk 2
      ⟨455, 459, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_154 :
    b6r1_01aababaa_odBoxOk 2
      ⟨459, 463, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_155 :
    b6r1_01aababaa_odBoxOk 2
      ⟨463, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_156 :
    b6r1_01aababaa_odBoxOk 2
      ⟨467, 471, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_157 :
    b6r1_01aababaa_odBoxOk 2
      ⟨471, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_158 :
    b6r1_01aababaa_odBoxOk 2
      ⟨475, 479, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_159 :
    b6r1_01aababaa_odBoxOk 2
      ⟨479, 483, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_160 :
    b6r1_01aababaa_odBoxOk 2
      ⟨483, 487, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_161 :
    b6r1_01aababaa_odBoxOk 2
      ⟨487, 491, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_162 :
    b6r1_01aababaa_odBoxOk 2
      ⟨491, 495, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_163 :
    b6r1_01aababaa_odBoxOk 2
      ⟨495, 499, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_164 :
    b6r1_01aababaa_odBoxOk 2
      ⟨499, 503, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_165 :
    b6r1_01aababaa_odBoxOk 2
      ⟨503, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_166 :
    b6r1_01aababaa_odBoxOk 2
      ⟨507, 511, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_167 :
    b6r1_01aababaa_odBoxOk 2
      ⟨511, 515, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_168 :
    b6r1_01aababaa_odBoxOk 2
      ⟨515, 519, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_169 :
    b6r1_01aababaa_odBoxOk 2
      ⟨519, 527, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_170 :
    b6r1_01aababaa_odBoxOk 2
      ⟨527, 535, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_171 :
    b6r1_01aababaa_odBoxOk 2
      ⟨535, 543, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_172 :
    b6r1_01aababaa_odBoxOk 2
      ⟨543, 551, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_173 :
    b6r1_01aababaa_odBoxOk 2
      ⟨551, 559, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_174 :
    b6r1_01aababaa_odBoxOk 2
      ⟨559, 567, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_175 :
    b6r1_01aababaa_odBoxOk 2
      ⟨567, 575, 64, 40, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_176 :
    b6r1_01aababaa_odBoxOk 2
      ⟨575, 583, 64, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_177 :
    b6r1_01aababaa_odBoxOk 2
      ⟨583, 591, 64, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_178 :
    b6r1_01aababaa_odBoxOk 2
      ⟨591, 599, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_179 :
    b6r1_01aababaa_odBoxOk 2
      ⟨599, 607, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_180 :
    b6r1_01aababaa_odBoxOk 2
      ⟨607, 615, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_181 :
    b6r1_01aababaa_odBoxOk 2
      ⟨615, 623, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_182 :
    b6r1_01aababaa_odBoxOk 2
      ⟨623, 631, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_183 :
    b6r1_01aababaa_odBoxOk 2
      ⟨631, 639, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_184 :
    b6r1_01aababaa_odBoxOk 2
      ⟨639, 647, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_185 :
    b6r1_01aababaa_odBoxOk 2
      ⟨647, 655, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_186 :
    b6r1_01aababaa_odBoxOk 2
      ⟨655, 663, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_187 :
    b6r1_01aababaa_odBoxOk 2
      ⟨663, 671, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_188 :
    b6r1_01aababaa_odBoxOk 2
      ⟨671, 679, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_189 :
    b6r1_01aababaa_odBoxOk 2
      ⟨679, 695, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_190 :
    b6r1_01aababaa_odBoxOk 2
      ⟨695, 711, 64, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_191 :
    b6r1_01aababaa_odBoxOk 2
      ⟨711, 727, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_192 :
    b6r1_01aababaa_odBoxOk 2
      ⟨727, 743, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_193 :
    b6r1_01aababaa_odBoxOk 2
      ⟨743, 759, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_194 :
    b6r1_01aababaa_odBoxOk 2
      ⟨759, 775, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_195 :
    b6r1_01aababaa_odBoxOk 2
      ⟨775, 791, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_196 :
    b6r1_01aababaa_odBoxOk 2
      ⟨791, 807, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_197 :
    b6r1_01aababaa_odBoxOk 2
      ⟨807, 823, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_198 :
    b6r1_01aababaa_odBoxOk 2
      ⟨823, 839, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_199 :
    b6r1_01aababaa_odBoxOk 2
      ⟨839, 855, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_200 :
    b6r1_01aababaa_odBoxOk 2
      ⟨855, 871, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_201 :
    b6r1_01aababaa_odBoxOk 2
      ⟨871, 887, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_202 :
    b6r1_01aababaa_odBoxOk 2
      ⟨887, 903, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_203 :
    b6r1_01aababaa_odBoxOk 2
      ⟨903, 919, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_204 :
    b6r1_01aababaa_odBoxOk 2
      ⟨919, 935, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_205 :
    b6r1_01aababaa_odBoxOk 2
      ⟨935, 951, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_206 :
    b6r1_01aababaa_odBoxOk 2
      ⟨951, 967, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_207 :
    b6r1_01aababaa_odBoxOk 2
      ⟨967, 999, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_208 :
    b6r1_01aababaa_odBoxOk 2
      ⟨999, 1031, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_209 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1031, 1063, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_210 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1063, 1095, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_211 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1095, 1127, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_212 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1127, 1159, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_213 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1159, 1191, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_214 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1191, 1223, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_215 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1223, 1255, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_216 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1255, 1287, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_217 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1287, 1319, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_218 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1319, 1351, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_219 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1351, 1383, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_220 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1383, 1415, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_221 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1415, 1447, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_222 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1447, 1479, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_223 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1479, 1543, 64, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_224 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1543, 1607, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_225 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1607, 1671, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_226 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1671, 1735, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_227 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1735, 1799, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_228 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1799, 1863, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_229 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1863, 1927, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_230 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1927, 1991, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_231 :
    b6r1_01aababaa_odBoxOk 2
      ⟨1991, 2055, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_232 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2055, 2119, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_233 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2119, 2183, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_234 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2183, 2247, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_235 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2247, 2311, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_236 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2311, 2375, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_237 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2375, 2439, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_238 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2439, 2503, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_239 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2503, 2631, 64, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_240 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2631, 2759, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_241 :
    b6r1_01aababaa_odBoxOk 2
      ⟨2759, 2887, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_242 :
    b6r1_01aababaa_odBoxOk 2
      ⟨5774, 5959, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_243 :
    b6r1_01aababaa_odBoxOk 2
      ⟨5959, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 2
      48 1
      151 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 2
      48 1
      3 1 (b6r1_01aababaa_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_59 <|
  hr
private theorem b6r1_01aababaa_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 2
      48 1
      384 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 2
      48 1
      151 32 (b6r1_01aababaa_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_119 <|
  hr
private theorem b6r1_01aababaa_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 2
      48 1
      607 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 2
      48 1
      384 64 (b6r1_01aababaa_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_179 <|
  hr
private theorem b6r1_01aababaa_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 2
      48 1
      2631 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 2
      48 1
      607 64 (b6r1_01aababaa_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_239 <|
  hr
private theorem b6r1_01aababaa_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 2
      48 1
      2631 64 b6r1_01aababaa_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od2_243 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_01aababaa_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 2
      48 1
      3 1 b6r1_01aababaa_od2_boxes = true :=
  b6r1_01aababaa_od2_ok_s0 <|
  b6r1_01aababaa_od2_ok_s1 <|
  b6r1_01aababaa_od2_ok_s2 <|
  b6r1_01aababaa_od2_ok_s3 <|
  b6r1_01aababaa_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
