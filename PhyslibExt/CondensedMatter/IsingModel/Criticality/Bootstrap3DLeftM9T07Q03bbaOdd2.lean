/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q03bbaCore

/-!
# Mixed Odd Chunk 2 for `[0.51675,0.517]x[1.398,1.39825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9t07q_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_03bba_od2_0 :
    m9t07q_03bba_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_1 :
    m9t07q_03bba_odBoxOk 2
      ⟨25, 26, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_2 :
    m9t07q_03bba_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_3 :
    m9t07q_03bba_odBoxOk 2
      ⟨53, 54, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_4 :
    m9t07q_03bba_odBoxOk 2
      ⟨54, 55, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_5 :
    m9t07q_03bba_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_6 :
    m9t07q_03bba_odBoxOk 2
      ⟨112, 113, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_7 :
    m9t07q_03bba_odBoxOk 2
      ⟨113, 114, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_8 :
    m9t07q_03bba_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_9 :
    m9t07q_03bba_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_10 :
    m9t07q_03bba_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_11 :
    m9t07q_03bba_odBoxOk 2
      ⟨117, 118, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_12 :
    m9t07q_03bba_odBoxOk 2
      ⟨118, 119, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_13 :
    m9t07q_03bba_odBoxOk 2
      ⟨119, 120, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_14 :
    m9t07q_03bba_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_15 :
    m9t07q_03bba_odBoxOk 2
      ⟨121, 122, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_16 :
    m9t07q_03bba_odBoxOk 2
      ⟨122, 123, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_17 :
    m9t07q_03bba_odBoxOk 2
      ⟨123, 124, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_18 :
    m9t07q_03bba_odBoxOk 2
      ⟨124, 125, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_19 :
    m9t07q_03bba_odBoxOk 2
      ⟨250, 251, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_20 :
    m9t07q_03bba_odBoxOk 2
      ⟨251, 252, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_21 :
    m9t07q_03bba_odBoxOk 2
      ⟨252, 253, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_22 :
    m9t07q_03bba_odBoxOk 2
      ⟨253, 254, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_23 :
    m9t07q_03bba_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_24 :
    m9t07q_03bba_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_25 :
    m9t07q_03bba_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_26 :
    m9t07q_03bba_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_27 :
    m9t07q_03bba_odBoxOk 2
      ⟨258, 259, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_28 :
    m9t07q_03bba_odBoxOk 2
      ⟨259, 260, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_29 :
    m9t07q_03bba_odBoxOk 2
      ⟨260, 261, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_30 :
    m9t07q_03bba_odBoxOk 2
      ⟨261, 262, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_31 :
    m9t07q_03bba_odBoxOk 2
      ⟨524, 525, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_32 :
    m9t07q_03bba_odBoxOk 2
      ⟨525, 526, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_33 :
    m9t07q_03bba_odBoxOk 2
      ⟨526, 527, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_34 :
    m9t07q_03bba_odBoxOk 2
      ⟨527, 528, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_35 :
    m9t07q_03bba_odBoxOk 2
      ⟨264, 265, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_36 :
    m9t07q_03bba_odBoxOk 2
      ⟨265, 266, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_37 :
    m9t07q_03bba_odBoxOk 2
      ⟨266, 267, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_38 :
    m9t07q_03bba_odBoxOk 2
      ⟨267, 268, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_39 :
    m9t07q_03bba_odBoxOk 2
      ⟨268, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_40 :
    m9t07q_03bba_odBoxOk 2
      ⟨269, 270, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_41 :
    m9t07q_03bba_odBoxOk 2
      ⟨270, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_42 :
    m9t07q_03bba_odBoxOk 2
      ⟨271, 272, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_43 :
    m9t07q_03bba_odBoxOk 2
      ⟨272, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_44 :
    m9t07q_03bba_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_45 :
    m9t07q_03bba_odBoxOk 2
      ⟨274, 275, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_46 :
    m9t07q_03bba_odBoxOk 2
      ⟨275, 276, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_47 :
    m9t07q_03bba_odBoxOk 2
      ⟨276, 277, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_48 :
    m9t07q_03bba_odBoxOk 2
      ⟨277, 278, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_49 :
    m9t07q_03bba_odBoxOk 2
      ⟨139, 140, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_50 :
    m9t07q_03bba_odBoxOk 2
      ⟨140, 141, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_51 :
    m9t07q_03bba_odBoxOk 2
      ⟨141, 142, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_52 :
    m9t07q_03bba_odBoxOk 2
      ⟨142, 143, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_53 :
    m9t07q_03bba_odBoxOk 2
      ⟨143, 144, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_54 :
    m9t07q_03bba_odBoxOk 2
      ⟨144, 145, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_55 :
    m9t07q_03bba_odBoxOk 2
      ⟨145, 146, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_56 :
    m9t07q_03bba_odBoxOk 2
      ⟨146, 147, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_57 :
    m9t07q_03bba_odBoxOk 2
      ⟨147, 148, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_58 :
    m9t07q_03bba_odBoxOk 2
      ⟨148, 149, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_59 :
    m9t07q_03bba_odBoxOk 2
      ⟨149, 150, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_60 :
    m9t07q_03bba_odBoxOk 2
      ⟨150, 151, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_61 :
    m9t07q_03bba_odBoxOk 2
      ⟨151, 152, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_62 :
    m9t07q_03bba_odBoxOk 2
      ⟨152, 153, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_63 :
    m9t07q_03bba_odBoxOk 2
      ⟨153, 154, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_64 :
    m9t07q_03bba_odBoxOk 2
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_65 :
    m9t07q_03bba_odBoxOk 2
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_66 :
    m9t07q_03bba_odBoxOk 2
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_67 :
    m9t07q_03bba_odBoxOk 2
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_68 :
    m9t07q_03bba_odBoxOk 2
      ⟨158, 159, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_69 :
    m9t07q_03bba_odBoxOk 2
      ⟨159, 160, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_70 :
    m9t07q_03bba_odBoxOk 2
      ⟨160, 161, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_71 :
    m9t07q_03bba_odBoxOk 2
      ⟨161, 162, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_72 :
    m9t07q_03bba_odBoxOk 2
      ⟨162, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_73 :
    m9t07q_03bba_odBoxOk 2
      ⟨163, 164, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_74 :
    m9t07q_03bba_odBoxOk 2
      ⟨164, 165, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_75 :
    m9t07q_03bba_odBoxOk 2
      ⟨165, 166, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_76 :
    m9t07q_03bba_odBoxOk 2
      ⟨166, 167, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_77 :
    m9t07q_03bba_odBoxOk 2
      ⟨167, 168, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_78 :
    m9t07q_03bba_odBoxOk 2
      ⟨168, 169, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_79 :
    m9t07q_03bba_odBoxOk 2
      ⟨169, 170, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_80 :
    m9t07q_03bba_odBoxOk 2
      ⟨170, 171, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_81 :
    m9t07q_03bba_odBoxOk 2
      ⟨171, 172, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_82 :
    m9t07q_03bba_odBoxOk 2
      ⟨172, 173, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_83 :
    m9t07q_03bba_odBoxOk 2
      ⟨346, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_84 :
    m9t07q_03bba_odBoxOk 2
      ⟨347, 348, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_85 :
    m9t07q_03bba_odBoxOk 2
      ⟨348, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_86 :
    m9t07q_03bba_odBoxOk 2
      ⟨349, 350, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_87 :
    m9t07q_03bba_odBoxOk 2
      ⟨350, 351, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_88 :
    m9t07q_03bba_odBoxOk 2
      ⟨351, 352, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_89 :
    m9t07q_03bba_odBoxOk 2
      ⟨352, 353, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_90 :
    m9t07q_03bba_odBoxOk 2
      ⟨353, 354, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_91 :
    m9t07q_03bba_odBoxOk 2
      ⟨354, 355, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_92 :
    m9t07q_03bba_odBoxOk 2
      ⟨355, 356, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_93 :
    m9t07q_03bba_odBoxOk 2
      ⟨356, 357, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_94 :
    m9t07q_03bba_odBoxOk 2
      ⟨357, 358, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_95 :
    m9t07q_03bba_odBoxOk 2
      ⟨358, 359, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_96 :
    m9t07q_03bba_odBoxOk 2
      ⟨359, 360, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_97 :
    m9t07q_03bba_odBoxOk 2
      ⟨360, 361, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_98 :
    m9t07q_03bba_odBoxOk 2
      ⟨361, 362, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_99 :
    m9t07q_03bba_odBoxOk 2
      ⟨362, 363, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_100 :
    m9t07q_03bba_odBoxOk 2
      ⟨363, 364, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_101 :
    m9t07q_03bba_odBoxOk 2
      ⟨364, 365, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_102 :
    m9t07q_03bba_odBoxOk 2
      ⟨365, 366, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_103 :
    m9t07q_03bba_odBoxOk 2
      ⟨366, 367, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_104 :
    m9t07q_03bba_odBoxOk 2
      ⟨367, 368, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_105 :
    m9t07q_03bba_odBoxOk 2
      ⟨368, 369, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_106 :
    m9t07q_03bba_odBoxOk 2
      ⟨369, 370, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_107 :
    m9t07q_03bba_odBoxOk 2
      ⟨370, 371, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_108 :
    m9t07q_03bba_odBoxOk 2
      ⟨371, 372, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_109 :
    m9t07q_03bba_odBoxOk 2
      ⟨372, 373, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_110 :
    m9t07q_03bba_odBoxOk 2
      ⟨373, 374, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_111 :
    m9t07q_03bba_odBoxOk 2
      ⟨374, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_112 :
    m9t07q_03bba_odBoxOk 2
      ⟨375, 376, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_113 :
    m9t07q_03bba_odBoxOk 2
      ⟨376, 377, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_114 :
    m9t07q_03bba_odBoxOk 2
      ⟨377, 378, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_115 :
    m9t07q_03bba_odBoxOk 2
      ⟨189, 190, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_116 :
    m9t07q_03bba_odBoxOk 2
      ⟨190, 191, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_117 :
    m9t07q_03bba_odBoxOk 2
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_118 :
    m9t07q_03bba_odBoxOk 2
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_119 :
    m9t07q_03bba_odBoxOk 2
      ⟨193, 194, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_120 :
    m9t07q_03bba_odBoxOk 2
      ⟨194, 195, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_121 :
    m9t07q_03bba_odBoxOk 2
      ⟨195, 196, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_122 :
    m9t07q_03bba_odBoxOk 2
      ⟨196, 197, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_123 :
    m9t07q_03bba_odBoxOk 2
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_124 :
    m9t07q_03bba_odBoxOk 2
      ⟨198, 199, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_125 :
    m9t07q_03bba_odBoxOk 2
      ⟨199, 200, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_126 :
    m9t07q_03bba_odBoxOk 2
      ⟨200, 201, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_127 :
    m9t07q_03bba_odBoxOk 2
      ⟨201, 202, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_128 :
    m9t07q_03bba_odBoxOk 2
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_129 :
    m9t07q_03bba_odBoxOk 2
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_130 :
    m9t07q_03bba_odBoxOk 2
      ⟨102, 103, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_131 :
    m9t07q_03bba_odBoxOk 2
      ⟨103, 104, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_132 :
    m9t07q_03bba_odBoxOk 2
      ⟨104, 105, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_133 :
    m9t07q_03bba_odBoxOk 2
      ⟨105, 106, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_134 :
    m9t07q_03bba_odBoxOk 2
      ⟨106, 107, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_135 :
    m9t07q_03bba_odBoxOk 2
      ⟨107, 108, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_136 :
    m9t07q_03bba_odBoxOk 2
      ⟨108, 109, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_137 :
    m9t07q_03bba_odBoxOk 2
      ⟨109, 110, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_138 :
    m9t07q_03bba_odBoxOk 2
      ⟨110, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_139 :
    m9t07q_03bba_odBoxOk 2
      ⟨111, 112, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_140 :
    m9t07q_03bba_odBoxOk 2
      ⟨112, 113, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_141 :
    m9t07q_03bba_odBoxOk 2
      ⟨113, 114, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_142 :
    m9t07q_03bba_odBoxOk 2
      ⟨114, 115, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_143 :
    m9t07q_03bba_odBoxOk 2
      ⟨115, 116, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_144 :
    m9t07q_03bba_odBoxOk 2
      ⟨116, 117, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_145 :
    m9t07q_03bba_odBoxOk 2
      ⟨117, 118, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_146 :
    m9t07q_03bba_odBoxOk 2
      ⟨118, 119, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_147 :
    m9t07q_03bba_odBoxOk 2
      ⟨119, 120, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_148 :
    m9t07q_03bba_odBoxOk 2
      ⟨120, 121, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_149 :
    m9t07q_03bba_odBoxOk 2
      ⟨121, 122, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_150 :
    m9t07q_03bba_odBoxOk 2
      ⟨61, 62, 8, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_151 :
    m9t07q_03bba_odBoxOk 2
      ⟨62, 63, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_152 :
    m9t07q_03bba_odBoxOk 2
      ⟨63, 64, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_153 :
    m9t07q_03bba_odBoxOk 2
      ⟨64, 65, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_154 :
    m9t07q_03bba_odBoxOk 2
      ⟨65, 66, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_155 :
    m9t07q_03bba_odBoxOk 2
      ⟨66, 67, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_156 :
    m9t07q_03bba_odBoxOk 2
      ⟨67, 68, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_157 :
    m9t07q_03bba_odBoxOk 2
      ⟨68, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_158 :
    m9t07q_03bba_odBoxOk 2
      ⟨69, 70, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_159 :
    m9t07q_03bba_odBoxOk 2
      ⟨70, 71, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_160 :
    m9t07q_03bba_odBoxOk 2
      ⟨71, 72, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_161 :
    m9t07q_03bba_odBoxOk 2
      ⟨72, 73, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_162 :
    m9t07q_03bba_odBoxOk 2
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_163 :
    m9t07q_03bba_odBoxOk 2
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_164 :
    m9t07q_03bba_odBoxOk 2
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_165 :
    m9t07q_03bba_odBoxOk 2
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_166 :
    m9t07q_03bba_odBoxOk 2
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_167 :
    m9t07q_03bba_odBoxOk 2
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_168 :
    m9t07q_03bba_odBoxOk 2
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_169 :
    m9t07q_03bba_odBoxOk 2
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_170 :
    m9t07q_03bba_odBoxOk 2
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_171 :
    m9t07q_03bba_odBoxOk 2
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_172 :
    m9t07q_03bba_odBoxOk 2
      ⟨83, 84, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_173 :
    m9t07q_03bba_odBoxOk 2
      ⟨84, 85, 8, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_174 :
    m9t07q_03bba_odBoxOk 2
      ⟨85, 86, 8, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_175 :
    m9t07q_03bba_odBoxOk 2
      ⟨86, 87, 8, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_176 :
    m9t07q_03bba_odBoxOk 2
      ⟨87, 89, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_177 :
    m9t07q_03bba_odBoxOk 2
      ⟨89, 91, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_178 :
    m9t07q_03bba_odBoxOk 2
      ⟨91, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_179 :
    m9t07q_03bba_odBoxOk 2
      ⟨93, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_180 :
    m9t07q_03bba_odBoxOk 2
      ⟨95, 97, 8, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_181 :
    m9t07q_03bba_odBoxOk 2
      ⟨97, 99, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_182 :
    m9t07q_03bba_odBoxOk 2
      ⟨99, 101, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_183 :
    m9t07q_03bba_odBoxOk 2
      ⟨101, 103, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_184 :
    m9t07q_03bba_odBoxOk 2
      ⟨103, 105, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_185 :
    m9t07q_03bba_odBoxOk 2
      ⟨105, 107, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_186 :
    m9t07q_03bba_odBoxOk 2
      ⟨107, 109, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_187 :
    m9t07q_03bba_odBoxOk 2
      ⟨109, 111, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_188 :
    m9t07q_03bba_odBoxOk 2
      ⟨111, 113, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_189 :
    m9t07q_03bba_odBoxOk 2
      ⟨113, 115, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_190 :
    m9t07q_03bba_odBoxOk 2
      ⟨115, 117, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_191 :
    m9t07q_03bba_odBoxOk 2
      ⟨117, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_192 :
    m9t07q_03bba_odBoxOk 2
      ⟨119, 121, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_193 :
    m9t07q_03bba_odBoxOk 2
      ⟨121, 125, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_194 :
    m9t07q_03bba_odBoxOk 2
      ⟨125, 129, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_195 :
    m9t07q_03bba_odBoxOk 2
      ⟨129, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_196 :
    m9t07q_03bba_odBoxOk 2
      ⟨133, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_197 :
    m9t07q_03bba_odBoxOk 2
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_198 :
    m9t07q_03bba_odBoxOk 2
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_199 :
    m9t07q_03bba_odBoxOk 2
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_200 :
    m9t07q_03bba_odBoxOk 2
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_201 :
    m9t07q_03bba_odBoxOk 2
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_202 :
    m9t07q_03bba_odBoxOk 2
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_203 :
    m9t07q_03bba_odBoxOk 2
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_204 :
    m9t07q_03bba_odBoxOk 2
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_205 :
    m9t07q_03bba_odBoxOk 2
      ⟨169, 173, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_206 :
    m9t07q_03bba_odBoxOk 2
      ⟨173, 177, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_207 :
    m9t07q_03bba_odBoxOk 2
      ⟨177, 181, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_208 :
    m9t07q_03bba_odBoxOk 2
      ⟨181, 189, 8, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_209 :
    m9t07q_03bba_odBoxOk 2
      ⟨189, 197, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_210 :
    m9t07q_03bba_odBoxOk 2
      ⟨197, 205, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_211 :
    m9t07q_03bba_odBoxOk 2
      ⟨205, 213, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_212 :
    m9t07q_03bba_odBoxOk 2
      ⟨213, 221, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_213 :
    m9t07q_03bba_odBoxOk 2
      ⟨221, 229, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_214 :
    m9t07q_03bba_odBoxOk 2
      ⟨229, 237, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_215 :
    m9t07q_03bba_odBoxOk 2
      ⟨237, 245, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_216 :
    m9t07q_03bba_odBoxOk 2
      ⟨245, 253, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_217 :
    m9t07q_03bba_odBoxOk 2
      ⟨253, 261, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_218 :
    m9t07q_03bba_odBoxOk 2
      ⟨261, 269, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_219 :
    m9t07q_03bba_odBoxOk 2
      ⟨269, 277, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_220 :
    m9t07q_03bba_odBoxOk 2
      ⟨277, 285, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_221 :
    m9t07q_03bba_odBoxOk 2
      ⟨285, 293, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_222 :
    m9t07q_03bba_odBoxOk 2
      ⟨293, 301, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_223 :
    m9t07q_03bba_odBoxOk 2
      ⟨301, 317, 8, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_224 :
    m9t07q_03bba_odBoxOk 2
      ⟨317, 333, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_225 :
    m9t07q_03bba_odBoxOk 2
      ⟨333, 349, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_226 :
    m9t07q_03bba_odBoxOk 2
      ⟨349, 365, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_227 :
    m9t07q_03bba_odBoxOk 2
      ⟨365, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bba_pPos m9t07q_03bba_pNeg m9t07q_03bba_pPosCol m9t07q_03bba_pNegCol
      2067 2068 5592 5593 4000 2
      48 1
      150 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bba_pPos m9t07q_03bba_pNeg m9t07q_03bba_pPosCol m9t07q_03bba_pNegCol
      2067 2068 5592 5593 4000 2
      48 1
      3 1 (m9t07q_03bba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_59 <|
  hr
private theorem m9t07q_03bba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bba_pPos m9t07q_03bba_pNeg m9t07q_03bba_pPosCol m9t07q_03bba_pNegCol
      2067 2068 5592 5593 4000 2
      48 1
      194 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bba_pPos m9t07q_03bba_pNeg m9t07q_03bba_pPosCol m9t07q_03bba_pNegCol
      2067 2068 5592 5593 4000 2
      48 1
      150 32 (m9t07q_03bba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_119 <|
  hr
private theorem m9t07q_03bba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bba_pPos m9t07q_03bba_pNeg m9t07q_03bba_pPosCol m9t07q_03bba_pNegCol
      2067 2068 5592 5593 4000 2
      48 1
      95 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bba_pPos m9t07q_03bba_pNeg m9t07q_03bba_pPosCol m9t07q_03bba_pNegCol
      2067 2068 5592 5593 4000 2
      48 1
      194 32 (m9t07q_03bba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_179 <|
  hr
private theorem m9t07q_03bba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bba_pPos m9t07q_03bba_pNeg m9t07q_03bba_pPosCol m9t07q_03bba_pNegCol
      2067 2068 5592 5593 4000 2
      48 1
      95 8 m9t07q_03bba_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bba_od2_227 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07q_03bba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bba_pPos m9t07q_03bba_pNeg m9t07q_03bba_pPosCol m9t07q_03bba_pNegCol
      2067 2068 5592 5593 4000 2
      48 1
      3 1 m9t07q_03bba_od2_boxes = true :=
  m9t07q_03bba_od2_ok_s0 <|
  m9t07q_03bba_od2_ok_s1 <|
  m9t07q_03bba_od2_ok_s2 <|
  m9t07q_03bba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
