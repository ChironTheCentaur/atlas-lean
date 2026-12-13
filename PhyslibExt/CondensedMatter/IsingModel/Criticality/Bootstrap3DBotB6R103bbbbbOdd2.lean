/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R103bbbbbCore

/-!
# Mixed Odd Chunk 2 for `[0.518312,0.5184]x[1.397375,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6r1_03bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_03bbbbb_od2_0 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨24, 25, 8, 45, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_1 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨25, 26, 8, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_2 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_3 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨53, 54, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_4 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_5 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_6 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_7 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_8 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_9 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_10 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_11 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨117, 118, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_12 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨118, 119, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_13 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨119, 120, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_14 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_15 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨121, 122, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_16 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨122, 123, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_17 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨123, 124, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_18 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨248, 249, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_19 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨249, 250, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_20 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨250, 251, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_21 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_22 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_23 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_24 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_25 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_26 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨256, 257, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_27 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨257, 258, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_28 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨258, 259, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_29 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨518, 519, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_30 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨519, 520, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_31 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨520, 521, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_32 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨521, 522, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_33 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨522, 523, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_34 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨523, 524, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_35 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨524, 525, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_36 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨525, 526, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_37 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨526, 527, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_38 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨527, 528, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_39 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨528, 529, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_40 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨529, 530, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_41 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_42 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨531, 532, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_43 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨532, 533, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_44 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨533, 534, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_45 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨267, 268, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_46 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨268, 269, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_47 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨269, 270, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_48 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨270, 271, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_49 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨271, 272, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_50 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨272, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_51 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_52 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨274, 275, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_53 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨275, 276, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_54 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨276, 277, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_55 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨277, 278, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_56 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨278, 279, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_57 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨279, 280, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_58 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨280, 281, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_59 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨281, 282, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_60 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨282, 283, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_61 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨283, 285, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_62 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨285, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_63 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨287, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_64 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨289, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_65 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨291, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_66 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨293, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_67 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨295, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_68 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨297, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_69 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨299, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_70 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨301, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_71 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨303, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_72 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_73 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_74 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_75 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_76 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨313, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_77 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_78 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_79 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨319, 321, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_80 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨321, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_81 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨323, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_82 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨325, 327, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_83 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨327, 329, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_84 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨329, 331, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_85 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨331, 333, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_86 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨333, 335, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_87 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨335, 337, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_88 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨337, 339, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_89 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨339, 341, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_90 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨341, 343, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_91 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨343, 344, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_92 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨344, 345, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_93 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨345, 346, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_94 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨346, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_95 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨347, 348, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_96 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨348, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_97 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨349, 350, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_98 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨350, 351, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_99 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨351, 352, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_100 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨352, 353, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_101 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨353, 354, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_102 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨354, 355, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_103 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨355, 356, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_104 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨356, 357, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_105 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨357, 358, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_106 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨358, 359, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_107 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨359, 360, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_108 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨360, 361, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_109 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨361, 362, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_110 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨724, 725, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_111 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨725, 726, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_112 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨726, 727, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_113 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨727, 728, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_114 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨728, 729, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_115 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨729, 730, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_116 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨730, 731, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_117 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨731, 732, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_118 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨732, 733, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_119 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨733, 734, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_120 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨734, 735, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_121 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨735, 736, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_122 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨736, 737, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_123 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨737, 738, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_124 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨738, 739, 128, 43, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_125 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1478, 1479, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_126 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1479, 1480, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_127 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1480, 1481, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_128 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1481, 1482, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_129 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1482, 1483, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_130 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1483, 1484, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_131 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1484, 1485, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_132 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1485, 1486, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_133 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1486, 1487, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_134 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1487, 1488, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_135 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1488, 1489, 256, 49, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_136 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1489, 1490, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_137 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1490, 1491, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_138 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1491, 1493, 256, 43, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_139 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1493, 1495, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_140 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1495, 1497, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_141 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1497, 1499, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_142 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1499, 1501, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_143 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1501, 1503, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_144 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1503, 1505, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_145 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1505, 1507, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_146 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1507, 1509, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_147 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1509, 1511, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_148 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1511, 1513, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_149 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1513, 1515, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_150 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1515, 1517, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_151 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1517, 1521, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_152 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1521, 1525, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_153 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1525, 1529, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_154 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1529, 1533, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_155 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1533, 1537, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_156 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1537, 1541, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_157 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1541, 1545, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_158 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1545, 1549, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_159 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1549, 1553, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_160 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1553, 1557, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_161 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1557, 1561, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_162 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1561, 1565, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_163 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1565, 1569, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_164 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1569, 1573, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_165 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1573, 1577, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_166 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1577, 1585, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_167 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1585, 1593, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_168 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1593, 1601, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_169 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1601, 1609, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_170 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1609, 1617, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_171 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1617, 1625, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_172 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1625, 1633, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_173 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1633, 1641, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_174 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1641, 1649, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_175 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1649, 1657, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_176 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1657, 1665, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_177 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1665, 1673, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_178 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1673, 1681, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_179 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1681, 1689, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_180 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1689, 1697, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_181 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1697, 1705, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_182 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1705, 1713, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_183 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1713, 1721, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_184 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1721, 1729, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_185 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1729, 1745, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_186 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1745, 1761, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_187 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1761, 1777, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_188 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1777, 1793, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_189 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1793, 1809, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_190 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1809, 1825, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_191 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1825, 1841, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_192 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1841, 1857, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_193 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1857, 1873, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_194 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1873, 1889, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_195 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1889, 1905, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_196 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1905, 1921, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_197 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1921, 1937, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_198 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1937, 1953, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_199 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1953, 1969, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_200 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1969, 1985, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_201 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨1985, 2001, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_202 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2001, 2017, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_203 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2017, 2033, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_204 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2033, 2049, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_205 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2049, 2065, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_206 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2065, 2081, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_207 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2081, 2113, 256, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_208 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2113, 2145, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_209 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2145, 2177, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_210 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2177, 2209, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_211 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2209, 2241, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_212 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2241, 2273, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_213 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2273, 2305, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_214 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2305, 2337, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_215 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2337, 2369, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_216 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2369, 2401, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_217 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2401, 2433, 256, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_218 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2433, 2465, 256, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_219 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2465, 2497, 256, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_220 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2497, 2529, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_221 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2529, 2561, 256, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_222 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2561, 2593, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_223 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2593, 2625, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_224 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2625, 2657, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_225 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2657, 2689, 256, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_226 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2689, 2721, 256, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_227 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2721, 2785, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_228 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2785, 2849, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_229 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2849, 2913, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_230 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2913, 2977, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_231 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨2977, 3041, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_232 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨3041, 3105, 256, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_233 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨3105, 3169, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_234 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨3169, 3233, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_235 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨3233, 3297, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_236 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨3297, 3361, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_237 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨3361, 3425, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_238 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨3425, 3489, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_239 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨3489, 3553, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_240 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨3553, 3617, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_241 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨3617, 3681, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_242 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨3681, 3745, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_243 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨3745, 3809, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_244 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨3809, 3873, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_245 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨3873, 4001, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_246 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨4001, 4129, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_247 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨4129, 4257, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_248 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨4257, 4385, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_249 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨4385, 4513, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_250 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨4513, 4641, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_251 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨4641, 4769, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_252 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨4769, 4897, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_253 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨4897, 5025, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_254 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨5025, 5153, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_255 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨5153, 5281, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_256 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨5281, 5409, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_257 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨5409, 5537, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_258 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨5537, 5665, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_259 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨5665, 5793, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_260 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨5793, 5921, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_261 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨5921, 6177, 256, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_262 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨6177, 6433, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_263 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨6433, 6689, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_264 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨6689, 6945, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_265 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨6945, 7201, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_266 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨7201, 7457, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_267 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨7457, 7713, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_268 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨7713, 7969, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_269 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨7969, 8225, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_270 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨8225, 8481, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_271 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨8481, 8737, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_272 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨8737, 8993, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_273 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨8993, 9249, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_274 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨9249, 9505, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_275 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨9505, 9761, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_276 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨9761, 10017, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_277 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨10017, 10529, 256, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_278 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨10529, 11041, 256, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_279 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨11041, 11553, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_280 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨23106, 23841, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_281 :
    b6r1_03bbbbb_odBoxOk 2
      ⟨23841, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_03bbbbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 2
      48 1
      282 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 2
      48 1
      3 1 (b6r1_03bbbbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_59 <|
  hr
private theorem b6r1_03bbbbb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 2
      48 1
      734 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 2
      48 1
      282 64 (b6r1_03bbbbb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_119 <|
  hr
private theorem b6r1_03bbbbb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 2
      48 1
      1689 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 2
      48 1
      734 128 (b6r1_03bbbbb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_179 <|
  hr
private theorem b6r1_03bbbbb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 2
      48 1
      3553 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 2
      48 1
      1689 256 (b6r1_03bbbbb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_239 <|
  hr
private theorem b6r1_03bbbbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 2
      48 1
      3553 256 b6r1_03bbbbb_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_03bbbbb_od2_281 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_03bbbbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_03bbbbb_pPos b6r1_03bbbbb_pNeg b6r1_03bbbbb_pPosCol b6r1_03bbbbb_pNegCol
      41465 41472 111790 111800 80000 2
      48 1
      3 1 b6r1_03bbbbb_od2_boxes = true :=
  b6r1_03bbbbb_od2_ok_s0 <|
  b6r1_03bbbbb_od2_ok_s1 <|
  b6r1_03bbbbb_od2_ok_s2 <|
  b6r1_03bbbbb_od2_ok_s3 <|
  b6r1_03bbbbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
