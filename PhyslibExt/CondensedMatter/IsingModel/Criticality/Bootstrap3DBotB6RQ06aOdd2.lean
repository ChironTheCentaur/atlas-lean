/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ06aCore

/-!
# Mixed Odd Chunk 2 for `[0.51735,0.517525]x[1.396,1.3962]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6rq_06a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rq_06a_od2_0 :
    b6rq_06a_odBoxOk 2
      ⟨24, 25, 8, 45, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_1 :
    b6rq_06a_odBoxOk 2
      ⟨25, 26, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_2 :
    b6rq_06a_odBoxOk 2
      ⟨26, 27, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_3 :
    b6rq_06a_odBoxOk 2
      ⟨54, 55, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_4 :
    b6rq_06a_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_5 :
    b6rq_06a_odBoxOk 2
      ⟨112, 113, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_6 :
    b6rq_06a_odBoxOk 2
      ⟨113, 114, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_7 :
    b6rq_06a_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_8 :
    b6rq_06a_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_9 :
    b6rq_06a_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_10 :
    b6rq_06a_odBoxOk 2
      ⟨117, 118, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_11 :
    b6rq_06a_odBoxOk 2
      ⟨118, 119, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_12 :
    b6rq_06a_odBoxOk 2
      ⟨119, 120, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_13 :
    b6rq_06a_odBoxOk 2
      ⟨120, 121, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_14 :
    b6rq_06a_odBoxOk 2
      ⟨121, 122, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_15 :
    b6rq_06a_odBoxOk 2
      ⟨122, 123, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_16 :
    b6rq_06a_odBoxOk 2
      ⟨123, 124, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_17 :
    b6rq_06a_odBoxOk 2
      ⟨124, 125, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_18 :
    b6rq_06a_odBoxOk 2
      ⟨250, 251, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_19 :
    b6rq_06a_odBoxOk 2
      ⟨251, 252, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_20 :
    b6rq_06a_odBoxOk 2
      ⟨252, 253, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_21 :
    b6rq_06a_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_22 :
    b6rq_06a_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_23 :
    b6rq_06a_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_24 :
    b6rq_06a_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_25 :
    b6rq_06a_odBoxOk 2
      ⟨257, 258, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_26 :
    b6rq_06a_odBoxOk 2
      ⟨258, 259, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_27 :
    b6rq_06a_odBoxOk 2
      ⟨259, 260, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_28 :
    b6rq_06a_odBoxOk 2
      ⟨520, 521, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_29 :
    b6rq_06a_odBoxOk 2
      ⟨521, 522, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_30 :
    b6rq_06a_odBoxOk 2
      ⟨522, 523, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_31 :
    b6rq_06a_odBoxOk 2
      ⟨523, 524, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_32 :
    b6rq_06a_odBoxOk 2
      ⟨524, 525, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_33 :
    b6rq_06a_odBoxOk 2
      ⟨525, 526, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_34 :
    b6rq_06a_odBoxOk 2
      ⟨526, 527, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_35 :
    b6rq_06a_odBoxOk 2
      ⟨527, 528, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_36 :
    b6rq_06a_odBoxOk 2
      ⟨528, 529, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_37 :
    b6rq_06a_odBoxOk 2
      ⟨529, 530, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_38 :
    b6rq_06a_odBoxOk 2
      ⟨530, 531, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_39 :
    b6rq_06a_odBoxOk 2
      ⟨531, 532, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_40 :
    b6rq_06a_odBoxOk 2
      ⟨266, 267, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_41 :
    b6rq_06a_odBoxOk 2
      ⟨267, 268, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_42 :
    b6rq_06a_odBoxOk 2
      ⟨268, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_43 :
    b6rq_06a_odBoxOk 2
      ⟨269, 270, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_44 :
    b6rq_06a_odBoxOk 2
      ⟨270, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_45 :
    b6rq_06a_odBoxOk 2
      ⟨271, 272, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_46 :
    b6rq_06a_odBoxOk 2
      ⟨272, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_47 :
    b6rq_06a_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_48 :
    b6rq_06a_odBoxOk 2
      ⟨274, 275, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_49 :
    b6rq_06a_odBoxOk 2
      ⟨275, 276, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_50 :
    b6rq_06a_odBoxOk 2
      ⟨276, 277, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_51 :
    b6rq_06a_odBoxOk 2
      ⟨277, 278, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_52 :
    b6rq_06a_odBoxOk 2
      ⟨139, 140, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_53 :
    b6rq_06a_odBoxOk 2
      ⟨140, 141, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_54 :
    b6rq_06a_odBoxOk 2
      ⟨141, 142, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_55 :
    b6rq_06a_odBoxOk 2
      ⟨142, 143, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_56 :
    b6rq_06a_odBoxOk 2
      ⟨143, 144, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_57 :
    b6rq_06a_odBoxOk 2
      ⟨144, 145, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_58 :
    b6rq_06a_odBoxOk 2
      ⟨145, 146, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_59 :
    b6rq_06a_odBoxOk 2
      ⟨146, 147, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_60 :
    b6rq_06a_odBoxOk 2
      ⟨147, 148, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_61 :
    b6rq_06a_odBoxOk 2
      ⟨148, 149, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_62 :
    b6rq_06a_odBoxOk 2
      ⟨149, 150, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_63 :
    b6rq_06a_odBoxOk 2
      ⟨150, 151, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_64 :
    b6rq_06a_odBoxOk 2
      ⟨151, 152, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_65 :
    b6rq_06a_odBoxOk 2
      ⟨152, 153, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_66 :
    b6rq_06a_odBoxOk 2
      ⟨153, 154, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_67 :
    b6rq_06a_odBoxOk 2
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_68 :
    b6rq_06a_odBoxOk 2
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_69 :
    b6rq_06a_odBoxOk 2
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_70 :
    b6rq_06a_odBoxOk 2
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_71 :
    b6rq_06a_odBoxOk 2
      ⟨158, 159, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_72 :
    b6rq_06a_odBoxOk 2
      ⟨159, 160, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_73 :
    b6rq_06a_odBoxOk 2
      ⟨160, 161, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_74 :
    b6rq_06a_odBoxOk 2
      ⟨161, 162, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_75 :
    b6rq_06a_odBoxOk 2
      ⟨162, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_76 :
    b6rq_06a_odBoxOk 2
      ⟨163, 164, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_77 :
    b6rq_06a_odBoxOk 2
      ⟨164, 165, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_78 :
    b6rq_06a_odBoxOk 2
      ⟨165, 166, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_79 :
    b6rq_06a_odBoxOk 2
      ⟨166, 167, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_80 :
    b6rq_06a_odBoxOk 2
      ⟨167, 168, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_81 :
    b6rq_06a_odBoxOk 2
      ⟨168, 169, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_82 :
    b6rq_06a_odBoxOk 2
      ⟨169, 170, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_83 :
    b6rq_06a_odBoxOk 2
      ⟨340, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_84 :
    b6rq_06a_odBoxOk 2
      ⟨341, 342, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_85 :
    b6rq_06a_odBoxOk 2
      ⟨342, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_86 :
    b6rq_06a_odBoxOk 2
      ⟨343, 344, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_87 :
    b6rq_06a_odBoxOk 2
      ⟨344, 345, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_88 :
    b6rq_06a_odBoxOk 2
      ⟨345, 346, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_89 :
    b6rq_06a_odBoxOk 2
      ⟨346, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_90 :
    b6rq_06a_odBoxOk 2
      ⟨347, 348, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_91 :
    b6rq_06a_odBoxOk 2
      ⟨348, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_92 :
    b6rq_06a_odBoxOk 2
      ⟨349, 350, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_93 :
    b6rq_06a_odBoxOk 2
      ⟨350, 351, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_94 :
    b6rq_06a_odBoxOk 2
      ⟨351, 352, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_95 :
    b6rq_06a_odBoxOk 2
      ⟨352, 353, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_96 :
    b6rq_06a_odBoxOk 2
      ⟨353, 354, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_97 :
    b6rq_06a_odBoxOk 2
      ⟨354, 355, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_98 :
    b6rq_06a_odBoxOk 2
      ⟨355, 356, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_99 :
    b6rq_06a_odBoxOk 2
      ⟨356, 357, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_100 :
    b6rq_06a_odBoxOk 2
      ⟨357, 358, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_101 :
    b6rq_06a_odBoxOk 2
      ⟨358, 359, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_102 :
    b6rq_06a_odBoxOk 2
      ⟨359, 360, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_103 :
    b6rq_06a_odBoxOk 2
      ⟨360, 361, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_104 :
    b6rq_06a_odBoxOk 2
      ⟨361, 362, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_105 :
    b6rq_06a_odBoxOk 2
      ⟨362, 363, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_106 :
    b6rq_06a_odBoxOk 2
      ⟨363, 364, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_107 :
    b6rq_06a_odBoxOk 2
      ⟨364, 365, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_108 :
    b6rq_06a_odBoxOk 2
      ⟨365, 366, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_109 :
    b6rq_06a_odBoxOk 2
      ⟨366, 367, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_110 :
    b6rq_06a_odBoxOk 2
      ⟨367, 368, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_111 :
    b6rq_06a_odBoxOk 2
      ⟨368, 369, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_112 :
    b6rq_06a_odBoxOk 2
      ⟨369, 370, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_113 :
    b6rq_06a_odBoxOk 2
      ⟨370, 371, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_114 :
    b6rq_06a_odBoxOk 2
      ⟨371, 372, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_115 :
    b6rq_06a_odBoxOk 2
      ⟨372, 373, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_116 :
    b6rq_06a_odBoxOk 2
      ⟨373, 374, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_117 :
    b6rq_06a_odBoxOk 2
      ⟨374, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_118 :
    b6rq_06a_odBoxOk 2
      ⟨375, 376, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_119 :
    b6rq_06a_odBoxOk 2
      ⟨376, 377, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_120 :
    b6rq_06a_odBoxOk 2
      ⟨377, 378, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_121 :
    b6rq_06a_odBoxOk 2
      ⟨189, 190, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_122 :
    b6rq_06a_odBoxOk 2
      ⟨190, 191, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_123 :
    b6rq_06a_odBoxOk 2
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_124 :
    b6rq_06a_odBoxOk 2
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_125 :
    b6rq_06a_odBoxOk 2
      ⟨193, 194, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_126 :
    b6rq_06a_odBoxOk 2
      ⟨194, 195, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_127 :
    b6rq_06a_odBoxOk 2
      ⟨195, 196, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_128 :
    b6rq_06a_odBoxOk 2
      ⟨196, 197, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_129 :
    b6rq_06a_odBoxOk 2
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_130 :
    b6rq_06a_odBoxOk 2
      ⟨198, 199, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_131 :
    b6rq_06a_odBoxOk 2
      ⟨199, 200, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_132 :
    b6rq_06a_odBoxOk 2
      ⟨200, 201, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_133 :
    b6rq_06a_odBoxOk 2
      ⟨201, 202, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_134 :
    b6rq_06a_odBoxOk 2
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_135 :
    b6rq_06a_odBoxOk 2
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_136 :
    b6rq_06a_odBoxOk 2
      ⟨102, 103, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_137 :
    b6rq_06a_odBoxOk 2
      ⟨103, 104, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_138 :
    b6rq_06a_odBoxOk 2
      ⟨104, 105, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_139 :
    b6rq_06a_odBoxOk 2
      ⟨105, 106, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_140 :
    b6rq_06a_odBoxOk 2
      ⟨106, 107, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_141 :
    b6rq_06a_odBoxOk 2
      ⟨107, 108, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_142 :
    b6rq_06a_odBoxOk 2
      ⟨108, 109, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_143 :
    b6rq_06a_odBoxOk 2
      ⟨109, 110, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_144 :
    b6rq_06a_odBoxOk 2
      ⟨110, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_145 :
    b6rq_06a_odBoxOk 2
      ⟨111, 112, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_146 :
    b6rq_06a_odBoxOk 2
      ⟨112, 113, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_147 :
    b6rq_06a_odBoxOk 2
      ⟨113, 114, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_148 :
    b6rq_06a_odBoxOk 2
      ⟨114, 115, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_149 :
    b6rq_06a_odBoxOk 2
      ⟨115, 116, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_150 :
    b6rq_06a_odBoxOk 2
      ⟨116, 117, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_151 :
    b6rq_06a_odBoxOk 2
      ⟨117, 118, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_152 :
    b6rq_06a_odBoxOk 2
      ⟨118, 119, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_153 :
    b6rq_06a_odBoxOk 2
      ⟨119, 120, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_154 :
    b6rq_06a_odBoxOk 2
      ⟨120, 121, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_155 :
    b6rq_06a_odBoxOk 2
      ⟨121, 122, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_156 :
    b6rq_06a_odBoxOk 2
      ⟨61, 62, 8, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_157 :
    b6rq_06a_odBoxOk 2
      ⟨62, 63, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_158 :
    b6rq_06a_odBoxOk 2
      ⟨63, 64, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_159 :
    b6rq_06a_odBoxOk 2
      ⟨64, 65, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_160 :
    b6rq_06a_odBoxOk 2
      ⟨65, 66, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_161 :
    b6rq_06a_odBoxOk 2
      ⟨66, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_162 :
    b6rq_06a_odBoxOk 2
      ⟨67, 68, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_163 :
    b6rq_06a_odBoxOk 2
      ⟨68, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_164 :
    b6rq_06a_odBoxOk 2
      ⟨69, 70, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_165 :
    b6rq_06a_odBoxOk 2
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_166 :
    b6rq_06a_odBoxOk 2
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_167 :
    b6rq_06a_odBoxOk 2
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_168 :
    b6rq_06a_odBoxOk 2
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_169 :
    b6rq_06a_odBoxOk 2
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_170 :
    b6rq_06a_odBoxOk 2
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_171 :
    b6rq_06a_odBoxOk 2
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_172 :
    b6rq_06a_odBoxOk 2
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_173 :
    b6rq_06a_odBoxOk 2
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_174 :
    b6rq_06a_odBoxOk 2
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_175 :
    b6rq_06a_odBoxOk 2
      ⟨80, 81, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_176 :
    b6rq_06a_odBoxOk 2
      ⟨81, 82, 8, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_177 :
    b6rq_06a_odBoxOk 2
      ⟨82, 83, 8, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_178 :
    b6rq_06a_odBoxOk 2
      ⟨83, 84, 8, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_179 :
    b6rq_06a_odBoxOk 2
      ⟨42, 43, 4, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_180 :
    b6rq_06a_odBoxOk 2
      ⟨43, 44, 4, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_181 :
    b6rq_06a_odBoxOk 2
      ⟨44, 45, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_182 :
    b6rq_06a_odBoxOk 2
      ⟨45, 46, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_183 :
    b6rq_06a_odBoxOk 2
      ⟨46, 47, 4, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_184 :
    b6rq_06a_odBoxOk 2
      ⟨47, 48, 4, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_185 :
    b6rq_06a_odBoxOk 2
      ⟨48, 49, 4, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_186 :
    b6rq_06a_odBoxOk 2
      ⟨49, 50, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_187 :
    b6rq_06a_odBoxOk 2
      ⟨50, 51, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_188 :
    b6rq_06a_odBoxOk 2
      ⟨51, 52, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_189 :
    b6rq_06a_odBoxOk 2
      ⟨52, 53, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_190 :
    b6rq_06a_odBoxOk 2
      ⟨53, 54, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_191 :
    b6rq_06a_odBoxOk 2
      ⟨54, 55, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_192 :
    b6rq_06a_odBoxOk 2
      ⟨55, 56, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_193 :
    b6rq_06a_odBoxOk 2
      ⟨56, 57, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_194 :
    b6rq_06a_odBoxOk 2
      ⟨57, 58, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_195 :
    b6rq_06a_odBoxOk 2
      ⟨58, 59, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_196 :
    b6rq_06a_odBoxOk 2
      ⟨59, 60, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_197 :
    b6rq_06a_odBoxOk 2
      ⟨60, 61, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_198 :
    b6rq_06a_odBoxOk 2
      ⟨61, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_199 :
    b6rq_06a_odBoxOk 2
      ⟨63, 65, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_200 :
    b6rq_06a_odBoxOk 2
      ⟨65, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_201 :
    b6rq_06a_odBoxOk 2
      ⟨67, 69, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_202 :
    b6rq_06a_odBoxOk 2
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_203 :
    b6rq_06a_odBoxOk 2
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_204 :
    b6rq_06a_odBoxOk 2
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_205 :
    b6rq_06a_odBoxOk 2
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_206 :
    b6rq_06a_odBoxOk 2
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_207 :
    b6rq_06a_odBoxOk 2
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_208 :
    b6rq_06a_odBoxOk 2
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_209 :
    b6rq_06a_odBoxOk 2
      ⟨83, 85, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_210 :
    b6rq_06a_odBoxOk 2
      ⟨85, 87, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_211 :
    b6rq_06a_odBoxOk 2
      ⟨87, 89, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_212 :
    b6rq_06a_odBoxOk 2
      ⟨89, 91, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_213 :
    b6rq_06a_odBoxOk 2
      ⟨91, 95, 4, 26, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_214 :
    b6rq_06a_odBoxOk 2
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_215 :
    b6rq_06a_odBoxOk 2
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_216 :
    b6rq_06a_odBoxOk 2
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_217 :
    b6rq_06a_odBoxOk 2
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_218 :
    b6rq_06a_odBoxOk 2
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_219 :
    b6rq_06a_odBoxOk 2
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_220 :
    b6rq_06a_odBoxOk 2
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_221 :
    b6rq_06a_odBoxOk 2
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_222 :
    b6rq_06a_odBoxOk 2
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_223 :
    b6rq_06a_odBoxOk 2
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_224 :
    b6rq_06a_odBoxOk 2
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_225 :
    b6rq_06a_odBoxOk 2
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_226 :
    b6rq_06a_odBoxOk 2
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_227 :
    b6rq_06a_odBoxOk 2
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_228 :
    b6rq_06a_odBoxOk 2
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_229 :
    b6rq_06a_odBoxOk 2
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_230 :
    b6rq_06a_odBoxOk 2
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_231 :
    b6rq_06a_odBoxOk 2
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_232 :
    b6rq_06a_odBoxOk 2
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_06a_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 2
      48 1
      147 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 2
      48 1
      3 1 (b6rq_06a_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_59 <|
  hr
private theorem b6rq_06a_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 2
      48 1
      377 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 2
      48 1
      147 32 (b6rq_06a_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_119 <|
  hr
private theorem b6rq_06a_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 2
      48 1
      43 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 2
      48 1
      377 64 (b6rq_06a_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_179 <|
  hr
private theorem b6rq_06a_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 2
      48 1
      43 4 b6rq_06a_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_06a_od2_232 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rq_06a_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_06a_pPos b6rq_06a_pNeg b6rq_06a_pPosCol b6rq_06a_pNegCol
      20694 20701 55840 55848 40000 2
      48 1
      3 1 b6rq_06a_od2_boxes = true :=
  b6rq_06a_od2_ok_s0 <|
  b6rq_06a_od2_ok_s1 <|
  b6rq_06a_od2_ok_s2 <|
  b6rq_06a_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
