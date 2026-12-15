/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C03bbbbaCore

/-!
# Mixed Odd Chunk 2 for `[0.517656,0.5177]x[1.3993,1.39935]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6r5c_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5c_03bbbba_od2_0 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_1 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨25, 26, 8, 45, 11, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_2 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_3 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨53, 54, 16, 45, 10, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_4 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 3, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_5 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_6 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_7 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_8 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_9 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_10 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_11 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨117, 118, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_12 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨118, 119, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_13 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨119, 120, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_14 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_15 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨121, 122, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_16 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨122, 123, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_17 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨123, 124, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_18 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨124, 125, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_19 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨250, 251, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_20 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨251, 252, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_21 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_22 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_23 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_24 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_25 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_26 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨257, 258, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_27 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨258, 259, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_28 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨259, 260, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_29 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨520, 521, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_30 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨521, 522, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_31 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨522, 523, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_32 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨523, 524, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_33 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨524, 525, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_34 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨525, 526, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_35 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨526, 527, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_36 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨527, 528, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_37 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨528, 529, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_38 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨529, 530, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_39 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_40 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨531, 532, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_41 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨532, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_42 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨533, 534, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_43 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨534, 535, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_44 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_45 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨268, 269, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_46 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨269, 270, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_47 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨270, 271, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_48 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨271, 272, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_49 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨272, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_50 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_51 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨274, 275, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_52 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨275, 276, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_53 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨276, 277, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_54 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨277, 278, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_55 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨278, 279, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_56 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨279, 280, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_57 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨140, 141, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_58 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨141, 142, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_59 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨142, 143, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_60 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨143, 144, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_61 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨144, 145, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_62 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨145, 146, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_63 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨146, 147, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_64 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨147, 148, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_65 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨148, 149, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_66 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨149, 150, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_67 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨150, 151, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_68 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨151, 152, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_69 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨152, 153, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_70 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨153, 154, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_71 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨154, 155, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_72 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨155, 156, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_73 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨156, 157, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_74 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨157, 158, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_75 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨158, 159, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_76 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨159, 160, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_77 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨160, 161, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_78 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨161, 162, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_79 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨162, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_80 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨163, 164, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_81 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨164, 165, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_82 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨165, 166, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_83 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨166, 167, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_84 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨167, 168, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_85 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨168, 169, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_86 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨169, 170, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_87 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨170, 171, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_88 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨171, 172, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_89 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨172, 173, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_90 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨173, 174, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_91 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨348, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_92 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨349, 350, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_93 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨350, 351, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_94 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨351, 352, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_95 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨352, 353, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_96 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨353, 354, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_97 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨354, 355, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_98 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨355, 356, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_99 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨356, 357, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_100 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨357, 358, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_101 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨358, 359, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_102 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨359, 360, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_103 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨360, 361, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_104 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨361, 362, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_105 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨362, 363, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_106 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨363, 364, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_107 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨728, 729, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_108 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨729, 730, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_109 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨730, 731, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_110 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨731, 732, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_111 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨732, 733, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_112 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨733, 734, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_113 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨734, 735, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_114 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨735, 736, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_115 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨736, 737, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_116 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨737, 738, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_117 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨738, 739, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_118 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨739, 740, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_119 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨740, 741, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_120 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨741, 742, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_121 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨742, 743, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_122 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨743, 744, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_123 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨744, 745, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_124 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨745, 746, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_125 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨746, 747, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_126 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨747, 748, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_127 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨748, 749, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_128 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨749, 750, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_129 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨750, 751, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_130 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨751, 752, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_131 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨376, 377, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_132 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨377, 378, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_133 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨378, 379, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_134 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨379, 380, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_135 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨380, 381, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_136 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨381, 382, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_137 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨382, 383, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_138 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_139 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_140 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_141 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_142 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_143 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_144 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨389, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_145 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨391, 393, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_146 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨393, 395, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_147 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨395, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_148 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨397, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_149 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨399, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_150 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_151 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨403, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_152 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨405, 407, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_153 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨407, 409, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_154 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨409, 411, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_155 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨411, 413, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_156 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨413, 415, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_157 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨415, 417, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_158 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨417, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_159 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨419, 421, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_160 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨421, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_161 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨425, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_162 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨429, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_163 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨433, 437, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_164 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨437, 441, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_165 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨441, 445, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_166 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨445, 449, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_167 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨449, 453, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_168 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨453, 457, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_169 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨457, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_170 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨461, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_171 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨465, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_172 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨469, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_173 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨473, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_174 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨477, 481, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_175 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨481, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_176 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨485, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_177 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨489, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_178 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨493, 497, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_179 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨497, 501, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_180 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨501, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_181 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨505, 513, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_182 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨513, 521, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_183 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨521, 529, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_184 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨529, 537, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_185 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨537, 545, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_186 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨545, 553, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_187 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨553, 561, 64, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_188 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨561, 569, 64, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_189 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨569, 577, 64, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_190 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨577, 585, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_191 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨585, 593, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_192 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨593, 601, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_193 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨601, 609, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_194 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨609, 617, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_195 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨617, 625, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_196 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨625, 633, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_197 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨633, 641, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_198 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨641, 649, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_199 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨649, 657, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_200 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨657, 665, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_201 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨665, 673, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_202 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨673, 681, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_203 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨681, 689, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_204 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨689, 705, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_205 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨705, 721, 64, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_206 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨721, 737, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_207 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨737, 753, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_208 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨753, 769, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_209 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨769, 785, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_210 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨785, 801, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_211 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨801, 817, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_212 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨817, 833, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_213 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨833, 849, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_214 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨849, 865, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_215 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨865, 881, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_216 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨881, 897, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_217 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨897, 913, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_218 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨913, 929, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_219 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨929, 945, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_220 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨945, 961, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_221 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨961, 977, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_222 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨977, 993, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_223 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨993, 1025, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_224 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1025, 1057, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_225 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1057, 1089, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_226 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1089, 1121, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_227 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1121, 1153, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_228 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1153, 1185, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_229 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1185, 1217, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_230 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1217, 1249, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_231 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1249, 1281, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_232 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1281, 1313, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_233 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1313, 1345, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_234 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1345, 1377, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_235 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1377, 1409, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_236 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1409, 1441, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_237 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1441, 1473, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_238 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1473, 1505, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_239 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1505, 1537, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_240 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1537, 1569, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_241 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1569, 1633, 64, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_242 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1633, 1697, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_243 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1697, 1761, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_244 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1761, 1825, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_245 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1825, 1889, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_246 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1889, 1953, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_247 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨1953, 2017, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_248 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨2017, 2081, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_249 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨2081, 2145, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_250 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨2145, 2209, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_251 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨2209, 2273, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_252 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨2273, 2337, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_253 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨2337, 2401, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_254 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨2401, 2465, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_255 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨2465, 2529, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_256 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨2529, 2593, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_257 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨2593, 2657, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_258 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨2657, 2785, 64, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_259 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨2785, 2913, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_260 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨5826, 5985, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_261 :
    b6r5c_03bbbba_odBoxOk 2
      ⟨5985, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_03bbbba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 2
      48 1
      143 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 2
      48 1
      3 1 (b6r5c_03bbbba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_59 <|
  hr
private theorem b6r5c_03bbbba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 2
      48 1
      741 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 2
      48 1
      143 32 (b6r5c_03bbbba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_119 <|
  hr
private theorem b6r5c_03bbbba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 2
      48 1
      501 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 2
      48 1
      741 128 (b6r5c_03bbbba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_179 <|
  hr
private theorem b6r5c_03bbbba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 2
      48 1
      1537 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 2
      48 1
      501 64 (b6r5c_03bbbba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_239 <|
  hr
private theorem b6r5c_03bbbba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 2
      48 1
      1537 64 b6r5c_03bbbba_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_03bbbba_od2_261 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r5c_03bbbba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_03bbbba_pPos b6r5c_03bbbba_pNeg b6r5c_03bbbba_pPosCol b6r5c_03bbbba_pNegCol
      82825 82832 223888 223896 160000 2
      48 1
      3 1 b6r5c_03bbbba_od2_boxes = true :=
  b6r5c_03bbbba_od2_ok_s0 <|
  b6r5c_03bbbba_od2_ok_s1 <|
  b6r5c_03bbbba_od2_ok_s2 <|
  b6r5c_03bbbba_od2_ok_s3 <|
  b6r5c_03bbbba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
